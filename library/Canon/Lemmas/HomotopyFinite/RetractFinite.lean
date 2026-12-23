/-
Mapping spaces out of retracts of grid complexes are π-finite.
-/
import Canon.Lemmas.HomotopyFinite.CubeExtension
import Canon.Topology.Homotopy.HomotopyCardinality
import Mathlib.Topology.CompactOpen

/-!
# Mapping spaces out of retracts of finite complexes

Let `M` be a retract of the points of a finite grid complex `K` and `X` a space.  A cube of maps
`M → X` with a fixed value on the boundary of the cube gives, through the retraction, a map on
`K × Iᵏ` with fixed values on `K × ∂Iᵏ`, and cubes with homotopic maps are homotopic.  The cells
outside `K × ∂Iᵏ` have dimension at least `k`, so the counting of extensions bounds the homotopy
groups of `C(M, X)` by those of `X`.

## Main results

* `HomotopyFinite.hasFiniteTotalHomotopy_of_retract`: if `X` is π-finite, so is `C(M, X)`.
-/

open Set Topology
open scoped unitInterval Topology

noncomputable section

namespace HomotopyFinite

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {K : Finset (GridCell ι)}
  {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [LocallyCompactSpace M]

/-- The cube with the coordinates cut off to the unit interval. -/
def clampCube {n : ℕ} (v : Fin n → ℝ) : I^(Fin n) :=
  fun i => projIcc 0 1 zero_le_one (v i)

/-- Cutting off is continuous. -/
theorem continuous_clampCube (n : ℕ) : Continuous (clampCube (n := n)) :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

/-- A point of the cube is not moved by the cut off. -/
theorem clampCube_coe {n : ℕ} (a : I^(Fin n)) : clampCube (fun i => (a i : ℝ)) = a :=
  funext fun i => projIcc_val zero_le_one (a i)

open Classical in
/-- The map on `K × Iᵏ` given by a cube of maps, through the retraction. -/
def spreadLoop [Nonempty X] (r : C(support K, M)) {k : ℕ} (γ : C(I^(Fin k), C(M, X)))
    (y : ι ⊕ Fin k → ℝ) : X :=
  if h : y ∘ Sum.inl ∈ support K then γ (clampCube (y ∘ Sum.inr)) (r ⟨_, h⟩)
  else Classical.arbitrary X

omit [Fintype ι] in
/-- The spread map is continuous over the complex. -/
theorem continuousOn_spreadLoop [Nonempty X] (r : C(support K, M)) {k : ℕ}
    (γ : C(I^(Fin k), C(M, X))) {S : Set (ι ⊕ Fin k → ℝ)}
    (hS : ∀ y ∈ S, y ∘ Sum.inl ∈ support K) : ContinuousOn (spreadLoop r γ) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun y : S =>
      (clampCube (y.1 ∘ Sum.inr), r ⟨y.1 ∘ Sum.inl, hS y.1 y.2⟩) := by
    refine Continuous.prodMk ((continuous_clampCube k).comp ?_) (r.continuous.comp ?_)
    · exact continuous_pi fun i => (continuous_apply (Sum.inr i)).comp continuous_subtype_val
    · have hl : Continuous fun y : S => y.1 ∘ Sum.inl :=
        continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val
      exact hl.subtype_mk _
  refine (γ.uncurry.continuous.comp h1).congr fun y => ?_
  simp only [Set.domRestrict_apply, spreadLoop, dif_pos (hS y.1 y.2)]
  rfl

/-- **Counting a homotopy group of a mapping space.**  The maps on `K × Iᵏ` with given values
on `K × ∂Iᵏ` control the `k`-th homotopy group of `C(M, X)`: if the homotopy groups of `X` in
degrees at least `k` are finite, it is finite, and if they are trivial, so is it. -/
theorem homotopyGroup_of_retract [Nonempty X] (hK : IsComplex K) (e : C(M, support K))
    (r : C(support K, M)) (hre : ∀ m, r (e m) = m) (k : ℕ) (f : C(M, X)) :
    ((∀ j, k ≤ j → ∀ x : X, Finite (π_ j X x)) → Finite (π_ k C(M, X) f)) ∧
      ((∀ j, k ≤ j → ∀ x : X, Subsingleton (π_ j X x)) → Subsingleton (π_ k C(M, X) f)) := by
  classical
  let u := unitCell (Fin k)
  let P : Finset (GridCell (ι ⊕ Fin k)) := (K ×ˢ faces u).image fun p => p.1.prod p.2
  let Q : Finset (GridCell (ι ⊕ Fin k)) := (K ×ˢ properFaces u).image fun p => p.1.prod p.2
  have hP : IsComplex P := hK.image_prod (isComplex_faces u)
  have hQ : IsComplex Q := hK.image_prod (isComplex_properFaces u)
  have hQP : Q ⊆ P := Finset.image_subset_image
    (Finset.product_subset_product subset_rfl (Finset.erase_subset _ _))
  have hdim : ∀ c ∈ P, c ∉ Q → k ≤ c.free.card := by
    intro c hc hcQ
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    obtain rfl := eq_unitCell_of_notMem_properFaces hb fun h =>
      hcQ (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, h⟩, rfl⟩)
    simp [GridCell.prod, unitCell, Finset.card_disjSum]
  have hPinl : ∀ y ∈ support P, y ∘ Sum.inl ∈ support K := fun y hy =>
    (mem_support_image_prod.1 hy).1
  have hQinr : ∀ y ∈ support Q, clampCube (y ∘ Sum.inr) ∈ Cube.boundary (Fin k) := by
    intro y hy
    have h2 := (mem_support_image_prod.1 hy).2
    rw [support_properFaces] at h2
    obtain ⟨-, i, hi⟩ := mem_boundary_unitCell.1 h2
    exact ⟨i, hi.imp (fun h => by simp [clampCube, show y (Sum.inr i) = 0 from h])
      fun h => by simp [clampCube, show y (Sum.inr i) = 1 from h]⟩
  let F : GenLoop (Fin k) C(M, X) f → (ι ⊕ Fin k → ℝ) → X := fun γ => spreadLoop r γ.1
  have hFc : ∀ γ, ContinuousOn (F γ) (support P) := fun γ => continuousOn_spreadLoop r γ.1 hPinl
  have hFQ : ∀ γ δ, EqOn (F γ) (F δ) (support Q) := by
    intro γ δ y hy
    have hy' := hPinl y (support_mono hQP hy)
    simp only [F, spreadLoop, dif_pos hy']
    rw [γ.2 _ (hQinr y hy), δ.2 _ (hQinr y hy)]
  have hcancel : ∀ γ δ, HomotopicOn (support P) (support Q) (F γ) (F δ) →
      GenLoop.Homotopic γ δ := by
    intro γ δ h
    obtain ⟨H, hH, h0, h1, hrel⟩ := h
    let J : (I × (I^(Fin k))) × M → ℝ × (ι ⊕ Fin k → ℝ) := fun z =>
      ((z.1.1 : ℝ), Sum.elim (e z.2 : ι → ℝ) fun i => (z.1.2 i : ℝ))
    have hJ : Continuous J := by
      refine Continuous.prodMk (by fun_prop) (continuous_pi fun s => ?_)
      rcases s with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact (continuous_apply i).comp
          (continuous_subtype_val.comp (e.continuous.comp continuous_snd))
      · fun_prop
    have hJP : ∀ z, (J z).2 ∈ support P := fun z => mem_support_image_prod.2
      ⟨(e z.2).2, by rw [support_faces]; exact mem_carrier_unitCell.2 fun i => (z.1.2 i).2⟩
    let Φ : C((I × (I^(Fin k))) × M, X) :=
      ⟨fun z => H (J z), hH.comp_continuous hJ fun z => ⟨z.1.1.2, hJP z⟩⟩
    have hval : ∀ (η : GenLoop (Fin k) C(M, X) f) (t : I) (a : I^(Fin k)) (m : M),
        F η (J ((t, a), m)).2 = η a m := by
      intro η t a m
      have hm : (J ((t, a), m)).2 ∘ Sum.inl ∈ support K := (e m).2
      have hc : clampCube (fun i => (a i : ℝ)) = a := clampCube_coe a
      simp only [F, spreadLoop, dif_pos hm]
      exact congrArg₂ (fun (b : I^(Fin k)) (m' : M) => η.1 b m') hc (hre m)
    refine ⟨⟨⟨Φ.curry, fun a => ContinuousMap.ext fun m => ?_,
      fun a => ContinuousMap.ext fun m => ?_⟩, fun t a ha => ContinuousMap.ext fun m => ?_⟩⟩
    · exact (h0 _ (hJP ((0, a), m))).trans (hval γ 0 a m)
    · exact (h1 _ (hJP ((1, a), m))).trans (hval δ 1 a m)
    · refine (hrel _ t.2 _ ?_).trans (hval γ t a m)
      refine mem_support_image_prod.2 ⟨(e m).2, ?_⟩
      rw [support_properFaces]
      obtain ⟨i, hi⟩ := ha
      exact mem_boundary_unitCell.2 ⟨fun j => (a j).2, i, hi.imp
        (fun h => by simp [h]) fun h => by simp [h]⟩
  refine ⟨fun hfin => ?_, fun hsub => ⟨fun a b => ?_⟩⟩
  · obtain ⟨T, hT, -, hcl⟩ := exists_finite_classes hQ hP hQP (F GenLoop.const)
      fun c hc hcQ => hfin _ (hdim c hc hcQ)
    choose pick hpick hpickh using fun γ => hcl (F γ) (hFc γ) (hFQ γ GenLoop.const)
    have := hT.to_subtype
    refine Finite.of_injective (fun a : π_ k C(M, X) f => (⟨_, hpick a.out⟩ : T)) fun a b h => ?_
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    refine Quotient.sound (hcancel _ _ ((hpickh a.out).trans (isClosed_support P) ?_
      (support_mono hQP)))
    rw [show pick a.out = pick b.out from congrArg Subtype.val h]
    exact (hpickh b.out).symm (support_mono hQP)
  · induction a using Quotient.inductionOn with | _ γ => ?_
    induction b using Quotient.inductionOn with | _ δ => ?_
    exact Quotient.sound (hcancel _ _ (homotopicOn_of_subsingleton hQ hP hQP (hFc γ) (hFc δ)
      (hFQ γ δ) fun c hc hcQ => hsub _ (hdim c hc hcQ)))

/-- **Mapping spaces out of retracts of finite complexes are π-finite.**  If `M` is a retract of
the points of a finite grid complex and `X` is π-finite, then `C(M, X)` is π-finite. -/
theorem hasFiniteTotalHomotopy_of_retract (hK : IsComplex K) (e : C(M, support K))
    (r : C(support K, M)) (hre : ∀ m, r (e m) = m) (hX : HasFiniteTotalHomotopy X) :
    HasFiniteTotalHomotopy C(M, X) := by
  obtain ⟨n, hn⟩ := hX
  refine ⟨n, ?_⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · have : Subsingleton C(M, X) := ⟨fun f g => ContinuousMap.ext fun m => isEmptyElim m⟩
    have hπ : ∀ k (f : C(M, X)), Subsingleton (π_ k C(M, X) f) := fun k f =>
      ⟨fun a b => Quotient.inductionOn₂ a b fun γ δ => congrArg (Quotient.mk _)
        (GenLoop.ext γ δ fun y => Subsingleton.elim _ _)⟩
    exact ⟨fun k f _ => hπ k f,
      have : Subsingleton (ZerothHomotopy C(M, X)) :=
        ⟨fun a b => Quotient.inductionOn₂ a b fun x y => congrArg _ (Subsingleton.elim x y)⟩
      inferInstance, fun k f _ => have := hπ k f; inferInstance⟩
  rcases isEmpty_or_nonempty X with hX' | hX'
  · have : IsEmpty C(M, X) := ⟨fun f => isEmptyElim (f hM.some)⟩
    exact ⟨fun k f _ => isEmptyElim f,
      have : IsEmpty (ZerothHomotopy C(M, X)) := ⟨fun a => isEmptyElim a.out⟩
      inferInstance, fun k f _ => isEmptyElim f⟩
  have hfin : ∀ j (x : X), Finite (π_ j X x) := by
    intro j x
    rcases j.eq_zero_or_pos with rfl | hj
    · have := hn.finite_zerothHomotopy
      exact Finite.of_equiv _ HomotopyGroup.pi0EquivZerothHomotopy.symm
    · exact hn.finite_homotopyGroup j x hj
  refine ⟨fun k f hk => (homotopyGroup_of_retract hK e r hre k f).2
    fun j hj x => hn.subsingleton_homotopyGroup j x (hk.trans_le hj), ?_,
    fun k f _ => (homotopyGroup_of_retract hK e r hre k f).1 fun j _ x => hfin j x⟩
  rcases isEmpty_or_nonempty C(M, X) with h | ⟨⟨f⟩⟩
  · have : IsEmpty (ZerothHomotopy C(M, X)) := ⟨fun a => isEmptyElim a.out⟩
    infer_instance
  · have := (homotopyGroup_of_retract hK e r hre 0 f).1 fun j _ x => hfin j x
    exact Finite.of_equiv _ (HomotopyGroup.pi0EquivZerothHomotopy (x := f))

end HomotopyFinite
