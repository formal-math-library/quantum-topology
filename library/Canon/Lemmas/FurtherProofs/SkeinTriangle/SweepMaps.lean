/-
Sweeps which are made inside of a wall.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TensorPairing
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.InnerSweep
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CommonCoefficients
import Canon.Lemmas.FurtherProofs.SkeinTriangle.IsoSweeps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckNumbers
import Canon.Lemmas.FurtherProofs.SkeinTriangle.WallAction

/-!
# Sweeps which are made inside of a wall

A sweep begins and ends at walls which lie inside of a larger wall.  Up to homotopy and signs its
map is a combination of the maps which count solutions outside of the larger wall.  The coefficients
are the numbers of solutions inside.  So two orbifolds which are the same inside have sweeps with
the same coefficients.

## Main results

* `FurtherProofs.SkeinTriangle.HasNeckAction.exists_isIsoSweep_iff`: the combination.
* `FurtherProofs.SkeinTriangle.IsIsoSweep.of_isReplica`: sweeps in two orbifolds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold OrbifoldSpace Bordism SingularCube

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {S : Slab r} {N J H H' : FloerSlice}
  {K K' : Wall F N.datum r} {w : Wall F J.datum r} {v : Wall F H.datum r} {v' : Wall F H'.datum r}
  {p : Passage K K'} {L : WallPart (fun _ : Unit => w) fun _ => 1}
  {I : WallPart (fun _ : Unit => v) fun _ => 1} {I' : WallPart (fun _ : Unit => v') fun _ => 1}
  {V : Family I.bundle Unit} {V' : Family I'.bundle Unit} {P : Family p.bundle ℝ}
  {Q : Family L.bundle ℝ} {a : p.toWallPart.Inner I} {a' : p.toWallPart.Inner I'}
  {b : L.Inner I} {b' : L.Inner I'}

/-- **Sweeps are made inside of a neck.**  A sweep begins and ends at walls inside of the wall `w`,
and `Q` is a sweep of the inside of `w`.  Then the map of the sweep is, up to homotopy and signs, a
combination of the maps which count solutions outside of `w`, with the numbers of `Q`. -/
theorem HasNeckAction.exists_isIsoSweep_iff {hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
    {u : J.Generator → ℤ} {q : J.Generator → J.Generator → J.Generator → ℤ}
    (hB : HasNeckAction hM w K K' u q) (hJ : J.IsEven) (hw : w.AreApart K 1 (-1))
    (hw' : w.AreApart K' 1 1) (hv : v.AreApart w 1 1) (hv' : v'.AreApart w 1 1) (hc : 4 ≤ c)
    (hr : c + 9 ≤ r) (hS : c + 7 ≤ S.lower) (hS' : S.upper + (c + 7) ≤ 2 * r)
    (hV : I.IsComplete V c) (hVd : V.HasDimensionsAlong I.ends ⊤ 1) (hV' : I'.IsComplete V' c)
    (hVd' : V'.HasDimensionsAlong I'.ends ⊤ 1) (a : p.toWallPart.Inner I)
    (a' : p.toWallPart.Inner I') (hQ : L.IsSweep b.neck b'.neck S V V' Q c)
    (σ : L.ends.SignSystem L.late (fun _ => 0) (fun _ => J.degree) fun _ => J.signs) :
    ∃ m : J.Generator → AddMonoid.End N.Chain, IsNeckAction u q N.boundary m ∧
      (IsIsoSweep a a' S V V' (c + 5) ↔ IsHomologyIso N.boundary N.boundary
        (∑ θ, σ.number hQ.isAlmostComplete.isIn.toIsOver univ (fun _ => θ) •
          m θ : AddMonoid.End N.Chain)) := by
  have hN (k) : (slice (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice) k).IsMorse := FloerSlice.isMorse _
  have h0 (k) : Nonempty (slice (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice) k).Slice := (FloerSlice.connectedSpace _).toNonempty
  obtain ⟨R⟩ := p.toWallPart.nonempty_of_place (Sum.rec (Sum.rec (fun _ => K) fun _ => w)
    (Sum.rec (fun _ => K') fun k => k.elim) : ∀ k, Wall F (slice (Sum.elim (fun _ : Unit => N)
      fun _ : Unit => J) (Sum.elim (fun _ : Unit => N) noSlice) k) r)
    (ε' := endSign (Unit ⊕ Unit) (Unit ⊕ Empty)) (by linarith)
    (Sum.rec (fun _ => by norm_num [endSign]) fun _ => by norm_num [endSign]) (by
      have hK : Disjoint K.core K'.core :=
        p.isPiece.disjoint_core (i := .inl ()) (j := .inr ()) nofun
      rintro ((_ | _) | _ | k) ((_ | _) | _ | l) h
      all_goals first
        | exact (h rfl).elim
        | exact k.elim
        | exact l.elim
        | exact hw.disjoint_core
        | exact hw.disjoint_core.symm
        | exact hw'.disjoint_core
        | exact hw'.disjoint_core.symm
        | exact hK
        | exact hK.symm) (by
      rintro ((_ | _) | _ | k) ((_ | _) | _ | l) x h hx
      all_goals first
        | exact (h rfl).elim
        | exact k.elim
        | exact l.elim
        | exact hw.place_le_of_mem_core hx
        | exact hw.symm.place_le_of_mem_core hx
        | exact hw'.place_le_of_mem_core hx
        | exact hw'.symm.place_le_of_mem_core hx
        | exact p.isPiece.place_le (k := .inl ()) (l := .inr ()) nofun hx
        | exact p.isPiece.place_le (k := .inr ()) (l := .inl ()) nofun hx)
    (Sum.rec (fun _ => ⟨.inl (.inl ()), fun _ _ => .inr rfl⟩)
      fun _ => ⟨.inr (.inl ()), fun _ _ => .inr rfl⟩)
  obtain ⟨B, hB, i, U, hi⟩ := hB R
  obtain ⟨s, hs⟩ := Countable.exists_injective_nat (Unit ⊕ Unit)
  obtain ⟨s', hs'⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  obtain ⟨τ⟩ := nonempty_signSystem R.ends R.late hs hs'
  obtain ⟨R₀, hR₀, -⟩ := R.exists_isComplete_of_hasFace (Λ := Unit) (β := Empty) hN
    (fun k => FloerSlice.exists_detects _) le_rfl (f := isEmptyElim) (p := isEmptyElim) isEmptyElim
    (by simp) isEmptyElim
  obtain ⟨P₀, hP₀, e, he⟩ := hQ.exists_isSweep a.neck a'.neck
    (hR₀.mono (by linarith)).isAlmostComplete hM hJ H.isMorse H'.isMorse hw hw' hv hv' (by linarith)
    (by linarith) (by linarith) (by linarith) hV hVd hV' hVd' σ τ
  let n : Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice) :=
      fun x y => τ.number hR₀.isIn.toIsOver univ (limits x y)
  have h1 : IsNeckAction u q N.boundary (neckMap n) :=
    isNeckAction_number hJ hB hs hs' τ _ _ hi hR₀.isIn.toIsOver (R₀ := 1)
      (fun l => QuaternionBundle.Ends.layeredData_subset one_pos
        (fun U hU => R.exists_time_pos U (isClopenOnStrata hU)) (hR₀.isIn.mem l).1)
      fun x z hz L hL hF hd => hR₀.isComplete.isRegularTo x z hz L hL hF (hd.trans zero_le_one)
  have h2 (x y : N.Generator) (θ : J.Generator) : τ.number hR₀.isIn.toIsOver univ
      (limits (Sum.rec (fun _ => x) fun _ => θ) (Sum.rec (fun _ => y) fun k => k.elim)) =
        outsideMatrix n θ x y :=
    congrArg (n _) (funext (Sum.rec (fun _ => rfl) fun k => k.elim))
  -- the sweep `P₀` is made inside of the wall
  have h3 : IsHomologyIso N.boundary N.boundary (ofMatrix fun x y =>
      p.signs.number hP₀.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y)) ↔
        IsHomologyIso N.boundary N.boundary
          (∑ θ, σ.number hQ.isAlmostComplete.isIn.toIsOver univ (fun _ => θ) •
            neckMap n θ : AddMonoid.End N.Chain) := by
    rw [sum_smul_neckMap]
    refine isHomologyIso_iff (m := 0) (σ := fun y => e * degreeSign (N.degree y)) (s := -1)
      (fun x => ?_) (fun x y h => ?_) fun x y => ?_
    · rw [mul_mul_mul_comm, TensorPairing.degreeSign_mul_self, ← Units.val_mul, Int.units_mul_self]
      rfl
    · rw [FloerSlice.degree_of_differential_ne_zero h, TensorPairing.degreeSign_add_one]
      simp
    · rw [he x y]
      refine (congrArg (_ - _ * ·) (Matrix.sum_apply x y _ _)).trans ?_
      simp only [h2]
      simp [mul_assoc]
  exact ⟨neckMap n, h1, fun h => h3.1 (h.isHomologyIso hM (by linarith) (by linarith)
    (by linarith) (by linarith) (hV.mono (by linarith)) hVd (hV'.mono (by linarith)) hVd' hP₀),
    fun h => ⟨P₀, hP₀, h3.2 h⟩⟩

/-- Systems of signs exist on the inside of a wall. -/
private theorem nonempty_signSystem_inside (L : WallPart (fun _ : Unit => w) fun _ => 1) :
    Nonempty (L.ends.SignSystem L.late (fun _ => 0) (fun _ => J.degree) fun _ => J.signs) := by
  choose σ hσ using FloerSlice.isNormal
  choose d hd hdσ using fun N => FloerSlice.exists_areNormalSigns (hσ N)
  exact QuaternionBundle.Ends.nonempty_signSystem (W := L.ends) (v := fun _ => J.unitForm)
    (fun _ => J.isRegular) (fun _ => hdσ J) (fun _ => hd J)
    (fun _ => (hσ J).isGivenBy J.isRegular) (L.ends.hasComplexSigns fun _ => J.isSmooth_unitForm)
    (fun _ _ _ _ => rfl) _

section Inside

variable {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [MeasurableSpace M₁] [BorelSpace M₁]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁ 4}
  {F₁ : QuaternionBundle T₁} {N₁ : FloerSlice} {K₁ K₁' : Wall F₁ N₁.datum r}
  {w₁ : Wall F₁ J.datum r} {v₁ : Wall F₁ H.datum r} {v₁' : Wall F₁ H'.datum r} {p₁ : Passage K₁ K₁'}
  {I₁ : WallPart (fun _ : Unit => v₁) fun _ => 1} {I₁' : WallPart (fun _ : Unit => v₁') fun _ => 1}
  {V₁ : Family I₁.bundle Unit} {V₁' : Family I₁'.bundle Unit} {a₁ : p₁.toWallPart.Inner I₁}
  {a₁' : p₁.toWallPart.Inner I₁'} {i : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Set M₁} {G : T₁.Stretch}

/-- **Sweeps in orbifolds which are the same inside of a wall.**  If a sweep is an isomorphism in
one of them, then so it is in the other one, provided that this is true for the combinations of the
maps which count solutions outside of the wall. -/
theorem IsIsoSweep.of_isReplica {hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
    {hM₁ : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁} {u : J.Generator → ℤ}
    {q : J.Generator → J.Generator → J.Generator → ℤ} (h : IsIsoSweep a a' S V V' (c + 12))
    (hB : HasNeckAction hM w K K' u q) (hB₁ : HasNeckAction hM₁ w₁ K₁ K₁' u q)
    (htr : ∀ {s : J.Generator → ℤ} {m m₁}, IsNeckAction u q N.boundary m →
      IsHomologyIso N.boundary N.boundary (∑ θ, s θ • m θ : AddMonoid.End N.Chain) →
      IsNeckAction u q N₁.boundary m₁ →
        IsHomologyIso N₁.boundary N₁.boundary (∑ θ, s θ • m₁ θ : AddMonoid.End N₁.Chain))
    (hJ : J.IsEven) (hw : w.AreApart K 1 (-1)) (hw' : w.AreApart K' 1 1) (hv : v.AreApart w 1 1)
    (hv' : v'.AreApart w 1 1) (hw₁ : w₁.AreApart K₁ 1 (-1)) (hw₁' : w₁.AreApart K₁' 1 1)
    (hv₁ : v₁.AreApart w₁ 1 1) (hv₁' : v₁'.AreApart w₁ 1 1) (hF : F₁.IsReplica F i U C G)
    (hiw : w₁.IsReplica w i C) (hiv : v₁.IsReplica v i C) (hiv' : v₁'.IsReplica v' i C)
    (his : ∀ x, w₁.place x < r + 3 → x ∈ i.source) (hit : ∀ x, w.place x < r + 3 → x ∈ i.target)
    (hCI : ∀ x ∈ C, x ∉ I₁.part) (hCI' : ∀ x ∈ C, x ∉ I₁'.part) (hc : 4 ≤ c) (hr : c + 16 ≤ r)
    (hS : c + 14 ≤ S.lower) (hS' : S.upper + (c + 14) ≤ 2 * r) (hV : I.IsComplete V c)
    (hVd : V.HasDimensionsAlong I.ends ⊤ 1) (hV' : I'.IsComplete V' c)
    (hVd' : V'.HasDimensionsAlong I'.ends ⊤ 1) (hV₁ : I₁.IsComplete V₁ c)
    (hVd₁ : V₁.HasDimensionsAlong I₁.ends ⊤ 1) (hV₁' : I₁'.IsComplete V₁' c)
    (hVd₁' : V₁'.HasDimensionsAlong I₁'.ends ⊤ 1) (hVV : WallPart.IsCopy i V₁ V)
    (hVV' : WallPart.IsCopy i V₁' V') : IsIsoSweep a₁ a₁' S V₁ V₁' (c + 12) := by
  have h0 (N : FloerSlice) : Nonempty N.datum.Slice := N.connectedSpace.toNonempty
  obtain ⟨L⟩ := p.toWallPart.nonempty_inside (v := w) (by linarith)
    (Sum.rec (fun _ => hw) fun _ => hw')
  obtain ⟨L₁⟩ := p₁.toWallPart.nonempty_inside (v := w₁) (by linarith)
    (Sum.rec (fun _ => hw₁) fun _ => hw₁')
  obtain ⟨b⟩ := L.nonempty_inner I (by linarith) fun _ => hv
  obtain ⟨b'⟩ := L.nonempty_inner I' (by linarith) fun _ => hv'
  obtain ⟨b₁⟩ := L₁.nonempty_inner I₁ (by linarith) fun _ => hv₁
  obtain ⟨b₁'⟩ := L₁.nonempty_inner I₁' (by linarith) fun _ => hv₁'
  obtain ⟨σ⟩ := nonempty_signSystem_inside L
  obtain ⟨σ₁⟩ := nonempty_signSystem_inside L₁
  have hL : L₁.IsReplica L i C := ⟨fun _ => hiw,
    fun x => his x (by simpa using L₁.isPiece.mem_iff.1 x.2 ()),
    fun x => hit x (by simpa using L.isPiece.mem_iff.1 x.2 ())⟩
  obtain ⟨Q, hQ, Q₁, hQ₁, hQQ⟩ := WallPart.exists_isSweep_number_eq b.neck b₁.neck b'.neck b₁'.neck
    hL hF hiv hiv' hM hM₁ (S := S) (c := c) (fun _ => J.isMorse) H.isMorse H'.isMorse
    (fun _ => J.exists_detects) H.exists_detects H'.exists_detects hc (by linarith) (by linarith)
    (by linarith) hCI hCI' hV hV₁ hVV hV' hV₁' hVV'
  obtain ⟨e, he⟩ := hQQ σ σ₁
  have hc' : c + 12 = c + 7 + 5 := by ring
  obtain ⟨m, hm, h1⟩ := hB.exists_isIsoSweep_iff hJ hw hw' hv hv' (c := c + 7) (by linarith)
    (by linarith) (by linarith) (by linarith) (hV.mono (by linarith)) hVd (hV'.mono (by linarith))
    hVd' a a' hQ σ
  obtain ⟨m₁, hm₁, h2⟩ := hB₁.exists_isIsoSweep_iff hJ hw₁ hw₁' hv₁ hv₁' (c := c + 7) (by linarith)
    (by linarith) (by linarith) (by linarith) (hV₁.mono (by linarith)) hVd₁
    (hV₁'.mono (by linarith)) hVd₁' a₁ a₁' hQ₁ σ₁
  rw [hc'] at h ⊢
  refine h2.2 (isHomologyIso_of_sign (e := (e : ℤ) • AddMonoidHom.id N₁.Chain) (s := 1)
    (fun a => ?_) (fun a => ?_) (fun a _ => ⟨0, ?_⟩) (htr hm (h1.1 h) hm₁))
  · show (e : ℤ) • (e : ℤ) • a = a
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  · exact (map_zsmul _ _ _).trans (one_smul _ _).symm
  · have h3 : (∑ θ, σ₁.number hQ₁.isAlmostComplete.isIn.toIsOver univ (fun _ => θ) • m₁ θ :
        AddMonoid.End N₁.Chain) = (e : ℤ) •
          ∑ θ, σ.number hQ.isAlmostComplete.isIn.toIsOver univ (fun _ => θ) • m₁ θ := by
      refine Eq.trans ?_ (map_sum (zsmulAddGroupHom (α := AddMonoid.End N₁.Chain) (e : ℤ)) (fun θ =>
        σ.number hQ.isAlmostComplete.isIn.toIsOver univ (fun _ => θ) • m₁ θ) Finset.univ).symm
      exact Finset.sum_congr rfl fun θ _ => by rw [he]; exact mul_smul _ _ (m₁ θ)
    rw [map_zero, add_zero]
    exact DFunLike.congr_fun h3 a

end Inside

end FurtherProofs.SkeinTriangle
