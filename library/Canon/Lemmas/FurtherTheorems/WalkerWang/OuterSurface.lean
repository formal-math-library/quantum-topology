/-
The boundary surface of a lattice in a solid torus.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.SolidTorusCount

/-!
# The boundary surface of a lattice in a solid torus

The triangles of the flags that face the outside of a solid torus make its boundary torus. So they
are one class of flags with as many edges as vertices and faces, and the flags at one edge of the
lattice are those round one edge of the torus.

## Main results

* `FurtherTheorems.WalkerWang.exists_outer_surface`
-/

open CombinatorialMapB Function LatticeConjectures LatticeConjectures.PlaquetteCurves
  LatticeConjectures.SimplexGluing FurtherNotions.BoundaryStrings Set Topology

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

/-- Flags at one edge of the lattice are joined without a change of the edge. -/
theorem changeSetoid_of_edge_eq {f g : L.Flag} (h : Γ.edge f.1.1.1 = Γ.edge g.1.1.1) :
    changeSetoid L.change {i | i ≠ 1} f g := by
  have key : ∀ {f g : L.Flag}, f.1.1.1 = g.1.1.1 → changeSetoid L.change {i | i ≠ 1} f g :=
    fun h => changeSetoid_mono L.change (by rintro i (rfl | rfl) <;> decide)
      (L.changeSetoid_of_dart_eq _ _ h)
  rcases (Γ.edge_eq_iff _ _).1 h with h | h
  · exact key h.symm
  · exact (changeSetoid L.change _).trans
      (changeSetoid_change L.change (S := {i | i ≠ 1}) (i := 0) (by decide) f)
      (key ((L.dart_otherEnd f).trans h.symm))

/-- **The boundary surface of a lattice in a solid torus** is made of the triangles of one class of
flags. It has as many edges as vertices and faces, and each edge of the lattice is on it at most
once. -/
theorem exists_outer_surface {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)
    (e : X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) :
    ∃ K : Quotient (changeSetoid L.change {i | i ≠ 3}),
      (∀ f : ClassFlag L.change {i | i ≠ 3} K,
        Quot.mk L.AreAdjacent (L.sidedGap (f.1.1.1, f.1.2)) ∈ S.outside) ∧
      let d := classChange L.change {i | i ≠ 3} K Fin.castSucc castSucc_ne_three
      Nat.card (Quotient (changeSetoid d {j | j ≠ 0})) +
          Nat.card (Quotient (changeSetoid d {j | j ≠ 2})) ≤
        Nat.card (Quotient (changeSetoid d {j | j ≠ 1})) ∧
      ∀ f g : ClassFlag L.change {i | i ≠ 3} K, Γ.edge f.1.1.1.1 = Γ.edge g.1.1.1.1 →
        changeSetoid d {j | j ≠ 1} f g := by
  classical
  have hregion : region L S.outside =
      keptPart L.change {f | Quot.mk _ (L.sidedGap (f.1.1, f.2)) ∈ S.outside} := by
    have h : ∀ f : L.Flag, flagCell L f = Quot.mk _ (L.sidedGap (f.1.1, f.2)) := by
      rintro ⟨f, _ | _⟩ <;> rfl
    ext y
    simp only [region, keptPart, h]
    rfl
  have h := S.hasPassage
  obtain ⟨e'⟩ := S.fills
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have := Fintype.ofFinite (Quotient (changeSetoid L.change {i | i ≠ 3}))
  obtain ⟨A, ⟨a⟩, hA, hcl, ⟨T⟩⟩ := exists_solidTorus
  let e₀ := ((Homeomorph.setCongr hregion.symm).trans (e'.symm.trans e)).trans a
  have hO : ∀ i ≠ 3, ∀ f, L.change i f ∈
      ({f | Quot.mk _ (L.sidedGap (f.1.1, f.2)) ∈ S.outside} : Set L.Flag) ↔
        f ∈ ({f | Quot.mk _ (L.sidedGap (f.1.1, f.2)) ∈ S.outside} : Set L.Flag) := fun i hi f => by
    simp only [mem_ofPred_eq, piece_change L hi]
  have hside : ∀ K : Quotient (changeSetoid L.change {i | i ≠ 3}), ∃ g : ℕ,
      Surface.IsOfType (Link L.change K) g 0 0 ∧
      4 * g + 2 * Nat.card (Σ i : Fin 3, Quotient (changeSetoid
        (classChange L.change {i | i ≠ 3} K Fin.castSucc castSucc_ne_three) {j | j ≠ i})) =
        Nat.card (ClassFlag L.change {i | i ≠ 3} K) + 4 := fun K => by
    have : Nonempty (ClassFlag L.change {i | i ≠ 3} K) := ⟨⟨K.out, K.out_eq⟩⟩
    exact Checks.CellulationBalls.exists_isOfType_space
      (ε := fun f : ClassFlag L.change {i | i ≠ 3} K => L.flagSign f.1)
      (fun i f => Subtype.ext (L.involutive_change i.castSucc f.1))
      (fun i f => L.flagSign_change i.castSucc f.1)
      (FlagSurface.changeSetoid_classChange_univ Fin.castSucc image_castSucc_ne.2.2.2 K)
  choose g hg hcount using hside
  have hchart : ∀ (f : L.Flag) (t : stdSimplex ℝ (Fin 4)), t.1 3 < 1 →
      ∃ b : EuclideanSpace ℝ (Fin 3) → SimplexGluing.Space L.change,
        IsOpenEmbedding b ∧ mk L.change f t ∈ range b := fun f t ht => by
    by_cases h0 : 0 < t.1 0
    · exact L.exists_vertexChart h f t h0
    refine L.exists_middleChart f t ?_
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    have hs : ∑ i, (t : Fin 4 → ℝ) i = 1 := t.2.2
    rw [Fin.sum_univ_four] at hs
    change ¬ 0 < (t : Fin 4 → ℝ) 0 at h0
    change (t : Fin 4 → ℝ) 3 < 1 at ht
    linarith
  have hE : Module.finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hsum := sum_genus_eq_one hE e₀ hO hA.isClosed hchart L.involutive_change hcl T hg
  obtain ⟨K, -, hK⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hout : ∀ f, Quotient.mk _ f = K → Quot.mk L.AreAdjacent (L.sidedGap (f.1.1, f.2)) ∈
      S.outside := fun f hf => by
    have hKO : K.out ∈ ({f | Quot.mk _ (L.sidedGap (f.1.1, f.2)) ∈ S.outside} : Set L.Flag) :=
      by_contra fun hn => hK (genus_eq_zero_of_out_notMem hE e₀ hO hA.isClosed hchart
        (fun x hx W hW hxW => exists_mem_frontier_ne T hx hW hxW) hn (hg K))
    exact (mem_iff_of_changeSetoid hO (by simp) (Quotient.exact (K.out_eq.trans hf.symm))).1 hKO
  refine ⟨K, fun f => hout f.1 f.2, ?_, fun f f' hff => ?_⟩
  · have hc := hcount K
    have h4 := card_le_four_mul_classes
      (classChange L.change {i | i ≠ 3} K Fin.castSucc castSucc_ne_three) 0 2
      (fun f => Subtype.ext (L.involutive_change 0 f.1))
      (fun f => Subtype.ext (L.involutive_change 2 f.1))
      fun f => Subtype.ext (L.change_zero_two f.1)
    rw [show ({0, 2} : Set (Fin 3)) = {j | j ≠ 1} by ext j; fin_cases j <;> simp] at h4
    rw [Nat.card_sigma, Fin.sum_univ_three] at hc
    omega
  · let u : stdSimplex ℝ (Fin 3) := ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩
    have hinj := injective_domainBase hO L.involutive_change hout hE hA.isClosed hcl e₀
      (hg K).isPlanarAt_of_closed (isPlanarAt_frontier T)
    refine Quotient.exact (class_eq_of_mk_eq (i := 1) _ (hinj ((domainBase_eq_iff e₀).2 ?_))
      (by simp [u] : u.1 1 ≠ 0) (u := u))
    rw [linkBase_mk, linkBase_mk]
    refine (mk_eq_iff L.change _ _ _ _).2 ⟨rfl, changeSetoid_mono L.change (fun i hi => ?_)
      (changeSetoid_of_edge_eq hff)⟩
    change (coneSimplex u 0 _).1 i = 0
    revert hi
    refine Fin.lastCases (fun _ => coneSimplex_last u 0 _) (fun j hj => ?_) i
    rw [coneSimplex_castSucc]
    have : j ≠ 1 := fun e => hj (e ▸ rfl)
    simp [u, this]

end FurtherTheorems.WalkerWang
