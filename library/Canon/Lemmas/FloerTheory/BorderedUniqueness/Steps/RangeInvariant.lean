/-
Unit cycles depend on the right circles only as point sets.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Steps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Transport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Reindex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Reorder

/-!
# Unit cycles and the order of the right circles

Two systems of the right piece with the same circles as point sets give the same generators, the
same tori and, at each path, the same discs; so one has a unit cycle exactly when the other has.

## Main results

* `FloerTheory.BorderedUniqueness.isRangeInvariant_hasUnitCycle`: the invariance.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {c c' : Fin H.genus → Circle → GluedSurface L H}
  {h : IsRightSystem L H c} {hx : CrossesLower L H c} {h' : IsRightSystem L H c'}
  {hx' : CrossesLower L H c'} {π : Equiv.Perm (Fin H.genus)}

section

variable (hπ : ∀ j, range (c' j) = range (c (π j)))
include hπ

/-- The β-circles of the two diagrams correspond. -/
theorem range_beta_of_perm (j : Fin H.genus) :
    range ((rightDiagram h' hx').beta j) = range ((rightDiagram h hx).beta (π j)) := by
  show range ((right L H).symm ∘ c' j) = range ((right L H).symm ∘ c (π j))
  rw [range_comp, range_comp, hπ]

/-- The two diagrams have the same generators. -/
theorem isGenerator_iff_of_perm (x : Set H.Surface) :
    (rightDiagram h hx).IsGenerator x ↔ (rightDiagram h' hx').IsGenerator x := by
  have hb : (rightDiagram h' hx').betaSet = (rightDiagram h hx).betaSet := by
    exact (iUnion_congr fun j => range_beta_of_perm (hx := hx) hπ j).trans
      (π.surjective.iUnion_comp fun j => range ((rightDiagram h hx).beta j))
  refine and_congr (by rw [hb]; rfl) (and_congr_left fun _ => ?_)
  refine Iff.trans ?_ (forall_congr' fun j => by
    rw [range_beta_of_perm (h := h) (hx := hx) hπ j]).symm
  exact (π.forall_congr_right (q := fun j => ∃! a, a ∈ x ∧
    a ∈ range ((rightDiagram h hx).beta j))).symm

/-- The upper circles of the two glued diagrams correspond. -/
theorem exists_perm_gluedBased :
    ∃ ρ : Equiv.Perm (Fin (gluedBased L H).d), ∀ k,
      (range ∘ (gluedBased L (rightDiagram h' hx')).upper) k =
        (range ∘ (gluedBased L (rightDiagram h hx)).upper) (ρ k) := by
  refine ⟨(upperIndex L H).trans
    ((Equiv.sumCongr (Equiv.refl _) π).trans (upperIndex L H).symm), fun k => ?_⟩
  rw [upper_gluedBased h hx, upper_gluedBased h' hx']
  show range (Sum.elim (fun j => left L H ∘ L.beta j) c' (upperIndex L H k)) =
    range (Sum.elim (fun j => left L H ∘ L.beta j) c (upperIndex L H ((upperIndex L H).symm
      (Equiv.sumCongr (Equiv.refl _) π (upperIndex L H k)))))
  rw [Equiv.apply_symm_apply]
  rcases upperIndex L H k with a | j
  · rfl
  · exact hπ j

/-- The upper circles of the two capped pieces correspond. -/
theorem range_upper_cappedBased (i : Fin 2) (k : Fin H.genus) :
    (range ∘ (cappedBased L (rightDiagram h' hx') i).upper) k =
      (range ∘ (cappedBased L (rightDiagram h hx) i).upper) (π k) := by
  have hr : ∀ {e : Fin H.genus → Circle → GluedSurface L H} (he : IsRightSystem L H e) j,
      right L H ∘ ((right L H).symm ∘ e j) = e j := fun he j =>
    funext fun s => (right L H).right_inv (he.mem_target j s).1
  show range (right L H ∘ ((right L H).symm ∘ c' k)) =
    range (right L H ∘ ((right L H).symm ∘ c (π k)))
  rw [hr h', hr h, hπ]

/-- A path regular on free discs for one capped piece is so for the other. -/
theorem isFreeRegular_of_perm (i : Fin 2)
    {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hJ : IsFreeRegular (cappedBased L (rightDiagram h hx) i) J) :
    IsFreeRegular (cappedBased L (rightDiagram h' hx') i) J :=
  have : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
  isRegularDisc_of_perm (S := GluedSurface L H)
    (range_upper_cappedBased (h := h) (hx := hx) (h' := h') (hx' := hx') hπ i) hJ

/-- Data of one capped piece are data of the other. -/
theorem exists_cappedData_of_perm (i : Fin 2)
    (D' : AnalyticData (cappedBased L (rightDiagram h' hx') i)) :
    ∃ D : AnalyticData (cappedBased L (rightDiagram h hx) i),
      D.marked = D'.marked ∧ ∀ J, D'.IsPath J → D.IsPath J := by
  have : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
  have hb : ∀ k, (range ∘ (cappedBased L (rightDiagram h hx) i).upper) k =
      (range ∘ (cappedBased L (rightDiagram h' hx') i).upper) (π.symm k) := fun k =>
    ((range_upper_cappedBased (h := h) (hx := hx) (h' := h') (hx' := hx') hπ i _).trans
      (congrArg _ (π.apply_symm_apply k))).symm
  have hT : torus (range ∘ (cappedBased L (rightDiagram h hx) i).upper) =
      torus (range ∘ (cappedBased L (rightDiagram h' hx') i).upper) :=
    torus_eq_of_perm (S := GluedSurface L H) hb
  exact ⟨{ marked := D'.marked
           nearDiagonal := D'.nearDiagonal
           metric := D'.metric
           isData := nearlySymmetricData_of_perm (S := GluedSurface L H) hb D'.isData
           meetsEveryRegion :=
             meetsEveryRegion_of_perm (S := GluedSurface L H) hb D'.meetsEveryRegion
           disjoint_closure := hT ▸ D'.disjoint_closure
           w_mem := D'.w_mem }, rfl, fun _ hJ => hJ⟩

/-- The two glued diagrams have the same upper torus. -/
theorem upperTorus_gluedBased_of_perm :
    TR.upperTorus (gluedBased L (rightDiagram h' hx')) =
      TR.upperTorus (gluedBased L (rightDiagram h hx)) := by
  obtain ⟨ρ, hρ⟩ := exists_perm_gluedBased (h := h) (hx := hx) (h' := h') (hx' := hx') hπ
  exact torus_eq_of_perm (S := GluedSurface L H) hρ

/-- Data of one glued diagram are data of the other. -/
theorem exists_gluedData_of_perm (D' : AnalyticData (gluedBased L (rightDiagram h' hx'))) :
    ∃ D : AnalyticData (gluedBased L (rightDiagram h hx)),
      D.marked = D'.marked ∧ ∀ J, D'.IsPath J ↔ D.IsPath J := by
  have : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
  obtain ⟨ρ, hρ⟩ := exists_perm_gluedBased (h := h) (hx := hx) (h' := h') (hx' := hx') hπ
  have hb : ∀ k, (range ∘ (gluedBased L (rightDiagram h hx)).upper) k =
      (range ∘ (gluedBased L (rightDiagram h' hx')).upper) (ρ.symm k) := fun k =>
    ((hρ _).trans (congrArg _ (ρ.apply_symm_apply k))).symm
  have hT : torus (range ∘ (gluedBased L (rightDiagram h hx)).upper) =
      torus (range ∘ (gluedBased L (rightDiagram h' hx')).upper) :=
    torus_eq_of_perm (S := GluedSurface L H) hb
  exact ⟨{ marked := D'.marked
           nearDiagonal := D'.nearDiagonal
           metric := D'.metric
           isData := nearlySymmetricData_of_perm (S := GluedSurface L H) hb D'.isData
           meetsEveryRegion :=
             meetsEveryRegion_of_perm (S := GluedSurface L H) hb D'.meetsEveryRegion
           disjoint_closure := hT ▸ D'.disjoint_closure
           w_mem := D'.w_mem }, rfl, fun _ => Iff.rfl⟩

/-- Regularity of all discs is the same. -/
theorem isRegularBothWays_of_perm
    {J : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hJ : IsRegularBothWays (gluedBased L (rightDiagram h' hx')) J) :
    IsRegularBothWays (gluedBased L (rightDiagram h hx)) J := by
  have hT := upperTorus_gluedBased_of_perm (h := h) (hx := hx) (h' := h') (hx' := hx') hπ
  unfold IsRegularBothWays at hJ ⊢
  simp only [hT] at hJ
  exact hJ

/-- The hat matrices agree at generators with the same points. -/
theorem hatMatrix_of_perm
    (J : ℝ → ∀ x : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d,
      TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x)
    (x y : (gluedBased L (rightDiagram h hx)).Generator)
    (x' y' : (gluedBased L (rightDiagram h' hx')).Generator) (ex : x'.1 = x.1) (ey : y'.1 = y.1) :
    hatMatrix (gluedBased L (rightDiagram h' hx')) J x' y' =
      hatMatrix (gluedBased L (rightDiagram h hx)) J x y := by
  obtain ⟨ρ, hρ⟩ := exists_perm_gluedBased (h := h) (hx := hx) (h' := h') (hx' := hx') hπ
  exact hatFloerDifferential_of_perm (S := (gluedBased L H).Surface) (π := Equiv.refl _)
    (fun _ => rfl) hρ _ J x y x' y' ex ey

omit hπ in
/-- A glued pair of one diagram is a glued pair of the other at generators with the same points. -/
theorem isGluedPair_of_coe_eq {z : (gluedBased L (rightDiagram h hx)).Generator}
    {x : L.Generator} {y : (rightDiagram h hx).Generator}
    (hp : IsGluedPair L (rightDiagram h hx) z x y)
    {z' : (gluedBased L (rightDiagram h' hx')).Generator} {y' : (rightDiagram h' hx').Generator}
    (hz : z'.1 = z.1) (hy : y'.1 = y.1) : IsGluedPair L (rightDiagram h' hx') z' x y' := by
  intro t ht
  rw [hy]
  exact hp t (ht.trans hz)

/-- **One direction.**  A diagram with the same circles has a unit cycle when one has. -/
theorem hasUnitCycle_of_perm {A : Type} [Fintype A] [DecidableEq A] {eL : A → L.Generator}
    {dA : Matrix A A (ZMod 2)} (hP : HasUnitCycle L (rightDiagram h hx) eL dA) :
    HasUnitCycle L (rightDiagram h' hx') eL dA := by
  classical
  intro _ _ _
  have hT := upperTorus_gluedBased_of_perm (h := h) (hx := hx) (h' := h') (hx' := hx') hπ
  have hinv : ∀ j, range (c j) = range (c' (π.symm j)) := fun j =>
    ((hπ _).trans (congrArg (fun k => range (c k)) (π.apply_symm_apply j))).symm
  let g : (gluedBased L (rightDiagram h hx)).Generator ≃
      (gluedBased L (rightDiagram h' hx')).Generator :=
    Equiv.subtypeEquivRight fun z => and_congr Iff.rfl (Set.ext_iff.1 hT z).symm
  let σ : MatchedGenerator L (rightDiagram h' hx') eL ≃
      MatchedGenerator L (rightDiagram h hx) eL :=
    Equiv.subtypeEquiv (Equiv.subtypeEquivRight fun x =>
      (isGenerator_iff_of_perm (hx := hx) hπ x).symm) fun y => Iff.rfl
  have hsub : ∀ {α : Type} {p q : α → Prop} (e : ∀ x, p x ↔ q x) (z : {x // p x}),
      (Equiv.subtypeEquivRight e z).1 = z.1 := fun _ _ => rfl
  have hg : ∀ x, (g x).1 = x.1 := hsub _
  let : Fintype (gluedBased L (rightDiagram h hx)).Generator := Fintype.ofEquiv _ g.symm
  let : Fintype (MatchedGenerator L (rightDiagram h hx) eL) := Fintype.ofEquiv _ σ
  obtain ⟨e, he, hX⟩ := hP
  have hσ : ∀ y, (σ y).1.1 = y.1.1 := fun y => hsub _ y.1
  have hm : ∀ y, matchedIdem L (rightDiagram h' hx') y =
      matchedIdem L (rightDiagram h hx) (σ y) := fun _ => rfl
  let τ : {p : A × MatchedGenerator L (rightDiagram h' hx') eL //
      chosenIdem L eL p.1 = matchedIdem L (rightDiagram h' hx') p.2} →
      {p : A × MatchedGenerator L (rightDiagram h hx) eL //
        chosenIdem L eL p.1 = matchedIdem L (rightDiagram h hx) p.2} :=
    fun p => ⟨(p.1.1, σ p.1.2), p.2.trans (hm p.1.2)⟩
  refine ⟨fun p => g (e (τ p)), fun p => isGluedPair_of_coe_eq (he (τ p)) (hg _) (hσ _).symm,
    fun X hXc hXi => ?_⟩
  obtain ⟨Q, F, hQ, hF, hFi, hw, hQX, hoff, hM⟩ := hX X hXc hXi
  obtain ⟨ρ, hρ⟩ := exists_perm_gluedBased (h := h) (hx := hx) (h' := h') (hx' := hx') hπ
  refine ⟨Q, F, hQ, hF, hFi, hw, hQX,
    hoff.trans (offCurves_eq_of_perm (S := GluedSurface L H) hρ).ge,
    fun M D' hQM hMF hmk => ?_⟩
  choose D hDm hDp using fun i =>
    exists_cappedData_of_perm (h := h) (hx := hx) (h' := h') (hx' := hx') hπ i (D' i)
  obtain ⟨N, hN, hJ⟩ := hM M D hQM hMF fun i => (hDm i).trans (hmk i)
  refine ⟨N, hN, fun J₁ hJ₁ hgood => ?_⟩
  have hgood₀ : IsGoodRight L (rightDiagram h hx) D J₁ :=
    ⟨hgood.1, fun i => ⟨hDp i _ (hgood.2 i).1,
      isFreeRegular_of_perm (h := h') (hx := hx') (h' := h) (hx' := hx) (π := π.symm)
        hinv i (hgood.2 i).2⟩⟩
  obtain ⟨V, hV, hsV, hU⟩ := hJ J₁ hJ₁ hgood₀
  refine ⟨V, hV, hsV, fun U P Dg hUo hsU hUV hDg hDP hsplit => ?_⟩
  obtain ⟨Dg₀, hm₀, hp₀⟩ :=
    exists_gluedData_of_perm (h := h) (hx := hx) (h' := h') (hx' := hx') hπ Dg
  obtain ⟨O, hO, hPO, hJO⟩ :=
    hU U P Dg₀ hUo hsU hUV (hm₀.trans hDg) ((hp₀ _).1 hDP) hsplit
  refine ⟨O, hO, hPO, fun J hJ' hDJ hreg => ?_⟩
  obtain ⟨dR, hR, hsplitR, hcyc⟩ := hJO J hJ' ((hp₀ _).1 hDJ)
    (isRegularBothWays_of_perm (h := h) (hx := hx) (h' := h') (hx' := hx') hπ hreg)
  have hd : ∀ x y, hatMatrix (gluedBased L (rightDiagram h' hx')) J (g x) (g y) =
      hatMatrix (gluedBased L (rightDiagram h hx)) J x y :=
    fun x y => hatMatrix_of_perm (h := h) (hx := hx) hπ J x y (g x) (g y) (hg x) (hg y)
  let e₁ : {p : A × MatchedGenerator L (rightDiagram h' hx') eL //
      chosenIdem L eL p.1 = matchedIdem L (rightDiagram h' hx') p.2} →
      (gluedBased L (rightDiagram h hx)).Generator := fun p => e (τ p)
  have he₁ : ∀ (p : {p : A × MatchedGenerator L (rightDiagram h hx) eL //
        chosenIdem L eL p.1 = matchedIdem L (rightDiagram h hx) p.2})
      (q : {p : A × MatchedGenerator L (rightDiagram h' hx') eL //
        chosenIdem L eL p.1 = matchedIdem L (rightDiagram h' hx') p.2}),
      p.1.1 = q.1.1 → p.1.2 = σ q.1.2 → e₁ q = e p := fun p q h1 h2 =>
    congrArg e (Subtype.ext (Prod.ext h1.symm h2.symm))
  exact ⟨dR.submatrix σ σ, hR.reindex σ hm,
    (hsplitR.reindex σ hm he₁).transport Function.injective_id (fun _ => rfl)
      (fun _ => rfl) g (fun p p' hp => by obtain rfl := Subtype.ext hp; rfl) hd,
    (hcyc.reindex σ hm he₁).transport Function.injective_id (fun _ => rfl)
      (fun _ => rfl) g (fun p p' hp => by obtain rfl := Subtype.ext hp; rfl) hd⟩

end

/-- **Unit cycles see the right circles only as point sets.** -/
theorem isRangeInvariant_hasUnitCycle {A : Type} [Fintype A] [DecidableEq A]
    (eL : A → L.Generator) (dA : Matrix A A (ZMod 2)) :
    IsRangeInvariant L fun H => HasUnitCycle L H eL dA := by
  intro H Q c c' h h' hcc
  obtain ⟨π, hπ⟩ := FloerAnalysis.Transport.exists_equiv_of_range_eq
    (FloerAnalysis.Transport.injective_range_of_disjoint h.system.disjoint)
    (FloerAnalysis.Transport.injective_range_of_disjoint h'.system.disjoint) hcc
  exact ⟨fun hP => hasUnitCycle_of_perm (π := π) hπ hP,
    fun hP => hasUnitCycle_of_perm (π := π.symm)
      (fun j => ((hπ _).trans (congrArg (fun k => range (c k)) (π.apply_symm_apply j))).symm) hP⟩

end FloerTheory.BorderedUniqueness

end
