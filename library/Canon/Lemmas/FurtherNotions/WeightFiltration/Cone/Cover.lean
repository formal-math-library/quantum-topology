/-
Smooth projective varieties over a projective variety, by their cones.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Quotient
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Transverse
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.ZariskiClosure

/-!
# Covering cones

A smooth projective variety with a regular map to a projective variety is given by the cone of its
homogeneous coordinates and by homogeneous polynomials.  Cones in different spaces have a disjoint
union in the product of the spaces.

## Main definitions

* `FurtherNotions.WeightFiltration.ConeCover T Z`: the cone of a smooth projective variety over `T`, in
  which the preimage of `Z` is a divisor with normal crossings.

## Main results

* `FurtherNotions.WeightFiltration.ConeCover.exists_sum`: disjoint unions.
* `FurtherNotions.WeightFiltration.ConeCover.exists_smoothProjectiveVariety`: the variety.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {m a b : ℕ}

/-- A **covering cone** of a part of the variety `T`: the homogeneous coordinates of the points of a
smooth projective variety, with homogeneous polynomials that give a regular map of it to `T`.  The
preimage of `Z` is a divisor with normal crossings. -/
structure ConeCover (T Z : Set (Grassmannian ℂ (Fin m → ℂ) a × Grassmannian ℂ (Fin m → ℂ) b)) where
  /-- The number of coordinates. -/
  dim : ℕ
  /-- The cone without its vertex. -/
  carrier : Set (Fin dim → ℂ)
  isPuncturedCone : IsPuncturedCone carrier
  isZariskiClosed : IsZariskiClosed (insert 0 carrier)
  /-- The index set of the polynomials. -/
  index : Type
  /-- The degrees of the polynomials. -/
  degree : index → ℕ
  /-- Multiples of the Plücker coordinates of the first subspace. -/
  fst : index → (Fin a → Fin m → ℂ) → MvPolynomial (Fin dim) ℂ
  /-- Multiples of the Plücker coordinates of the second subspace. -/
  snd : index → (Fin b → Fin m → ℂ) → MvPolynomial (Fin dim) ℂ
  isHomogeneous_fst : ∀ k v, (fst k v).IsHomogeneous (degree k)
  isHomogeneous_snd : ∀ k w, (snd k w).IsHomogeneous (degree k)
  exists_ne_zero : ∀ x ∈ carrier, ∃ k, (∃ v, eval x (fst k v) ≠ 0) ∧ ∃ w, eval x (snd k w) ≠ 0
  exists_mem : ∀ x ∈ carrier, ∃ t ∈ T, ∀ k, IsPluckerMultiple (fun v => eval x (fst k v)) t.1 ∧
    IsPluckerMultiple (fun w => eval x (snd k w)) t.2
  isCrossingAt : ∀ x ∈ carrier, IsCrossingAt carrier {x | ∃ t ∈ Z, ∀ k,
    IsPluckerMultiple (fun v => eval x (fst k v)) t.1 ∧
      IsPluckerMultiple (fun w => eval x (snd k w)) t.2} x

/-- A finite union of Zariski closed sets is Zariski closed. -/
theorem isZariskiClosed_iUnion {ι Λ : Type*} [Finite Λ] {A : Λ → Set (ι → ℂ)}
    (hA : ∀ l, IsZariskiClosed (A l)) : IsZariskiClosed (⋃ l, A l) := by
  classical
  have := Fintype.ofFinite Λ
  have key : ∀ s : Finset Λ, IsZariskiClosed (⋃ l ∈ s, A l) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨{1}, by simp⟩
    | insert l s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hA l).union ih
  simpa using key Finset.univ

namespace ConeCover

variable {T Z : Set (Grassmannian ℂ (Fin m → ℂ) a × Grassmannian ℂ (Fin m → ℂ) b)}

/-- The polynomials give at the point `x` multiples of the Plücker coordinates of the pair `t`. -/
def IsOver (C : ConeCover T Z) (x : Fin C.dim → ℂ)
    (t : Grassmannian ℂ (Fin m → ℂ) a × Grassmannian ℂ (Fin m → ℂ) b) : Prop :=
  ∀ k, IsPluckerMultiple (fun v => eval x (C.fst k v)) t.1 ∧
    IsPluckerMultiple (fun w => eval x (C.snd k w)) t.2

/-- **Disjoint unions of covering cones.** -/
theorem exists_sum {Λ : Type} [Finite Λ] (C : Λ → ConeCover T Z) : ∃ D : ConeCover T Z,
    ∀ l, ∀ x ∈ (C l).carrier, ∀ t, (C l).IsOver x t → ∃ y ∈ D.carrier, D.IsOver y t := by
  classical
  have := Fintype.ofFinite Λ
  let e := Fintype.equivFin (Σ l, Fin (C l).dim)
  -- the part of a vector that belongs to `l`
  let p (l : Λ) (y : Fin (Fintype.card (Σ l, Fin (C l).dim)) → ℂ) : Fin (C l).dim → ℂ :=
    fun i => y (e ⟨l, i⟩)
  let D : Set (Fin (Fintype.card (Σ l, Fin (C l).dim)) → ℂ) :=
    {y | ∃ l, p l y ∈ (C l).carrier ∧ ∀ l', l' ≠ l → p l' y = 0}
  let F (k : Σ l, (C l).index × Fin (C l).dim) (v : Fin a → Fin m → ℂ) :
      MvPolynomial (Fin (Fintype.card (Σ l, Fin (C l).dim))) ℂ :=
    X (e ⟨k.1, k.2.2⟩) * rename (fun i => e ⟨k.1, i⟩) ((C k.1).fst k.2.1 v)
  let G (k : Σ l, (C l).index × Fin (C l).dim) (v : Fin b → Fin m → ℂ) :
      MvPolynomial (Fin (Fintype.card (Σ l, Fin (C l).dim))) ℂ :=
    X (e ⟨k.1, k.2.2⟩) * rename (fun i => e ⟨k.1, i⟩) ((C k.1).snd k.2.1 v)
  have hF : ∀ k v y, eval y (F k v) = p k.1 y k.2.2 * eval (p k.1 y) ((C k.1).fst k.2.1 v) :=
    fun k v y => by
      simp only [F, map_mul, eval_X, eval_rename]
      rfl
  have hG : ∀ k v y, eval y (G k v) = p k.1 y k.2.2 * eval (p k.1 y) ((C k.1).snd k.2.1 v) :=
    fun k v y => by
      simp only [G, map_mul, eval_X, eval_rename]
      rfl
  have hover : ∀ l y, p l y ∈ (C l).carrier → (∀ l', l' ≠ l → p l' y = 0) → ∀ t,
      (∀ k, IsPluckerMultiple (fun v => eval y (F k v)) t.1 ∧
        IsPluckerMultiple (fun w => eval y (G k w)) t.2) ↔ (C l).IsOver (p l y) t := by
    intro l y hy hy' t
    simp only [hF, hG]
    constructor
    · intro h k
      obtain ⟨i, hi⟩ :=
        Function.ne_iff.1 (ne_of_mem_of_not_mem hy (C l).isPuncturedCone.zero_notMem)
      have h1 := h ⟨l, k, i⟩
      have h2 : ∀ z : ℂ, (p l y i)⁻¹ * (p l y i * z) = z := fun z => inv_mul_cancel_left₀ hi z
      have h3 := h1.1.smul (p l y i)⁻¹
      have h4 := h1.2.smul (p l y i)⁻¹
      simp only [h2] at h3 h4
      exact ⟨h3, h4⟩
    · rintro h ⟨l', k, i⟩
      by_cases hl : l' = l
      · subst hl
        exact ⟨(h k).1.smul _, (h k).2.smul _⟩
      · obtain ⟨φ, hφ⟩ := exists_isCoframe t.1
        obtain ⟨ψ, hψ⟩ := exists_isCoframe t.2
        exact ⟨⟨φ, hφ, 0, fun v => by simp [hy' l' hl]⟩, ψ, hψ, 0, fun v => by simp [hy' l' hl]⟩
  have hsurj : ∀ x : ∀ l, Fin (C l).dim → ℂ, ∃ y, ∀ l, p l y = x l := fun x =>
    ⟨fun j => x (e.symm j).1 (e.symm j).2, fun l => funext fun i =>
      congrArg (fun q : Σ l, Fin (C l).dim => x q.1 q.2) (e.symm_apply_apply ⟨l, i⟩)⟩
  have hzero : ∀ y, (∀ l, p l y = 0) → y = 0 := fun y h => funext fun j => by
    have := congrFun (h (e.symm j).1) (e.symm j).2
    rwa [show p (e.symm j).1 y (e.symm j).2 = y (e (e.symm j)) from rfl, e.apply_symm_apply] at this
  have hclosed : IsZariskiClosed (insert 0 D) := by
    have h1 : insert 0 D = {0} ∪ ⋃ l, {y | p l y ∈ insert 0 (C l).carrier} ∩
        {y | ∀ l', l' ≠ l → p l' y = 0} := by
      ext y
      simp only [Set.mem_insert_iff, Set.singleton_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      refine ⟨Or.imp_right fun ⟨l, hl, hl'⟩ => ⟨l, .inr hl, hl'⟩, ?_⟩
      rintro (h | ⟨l, h | h, hl'⟩)
      · exact .inl h
      · refine .inl (hzero y fun l' => ?_)
        by_cases hl : l' = l
        · exact hl ▸ h
        · exact hl' l' hl
      · exact .inr ⟨l, h, hl'⟩
    rw [h1]
    refine IsZariskiClosed.union ⟨Set.range X, fun y => by simp [_root_.funext_iff]⟩
      (isZariskiClosed_iUnion fun l => ?_)
    obtain ⟨P, hP⟩ := (C l).isZariskiClosed.preimage_comp fun i => e ⟨l, i⟩
    refine ⟨P ∪ {q | ∃ l' i, l' ≠ l ∧ q = X (e ⟨l', i⟩)}, fun y => ?_⟩
    simp only [Set.mem_union, or_imp, forall_and]
    refine and_congr (hP y) ⟨?_, fun h l' hl => funext fun i => ?_⟩
    · rintro h _ ⟨l', i, hl, rfl⟩
      rw [eval_X]
      exact congrFun (h l' hl) i
    · simpa using h _ ⟨l', i, hl, rfl⟩
  refine ⟨{
    dim := _
    carrier := D
    isPuncturedCone := ⟨fun ⟨l, hl, _⟩ => (C l).isPuncturedCone.zero_notMem hl,
      fun {c} hc {y} ⟨l, hl, hl'⟩ => ⟨l, (C l).isPuncturedCone.smul_mem hc hl,
        fun l' h => (congrArg (c • ·) (hl' l' h)).trans (smul_zero c)⟩⟩
    isZariskiClosed := hclosed
    index := Σ l, (C l).index × Fin (C l).dim
    degree := fun k => 1 + (C k.1).degree k.2.1
    fst := F
    snd := G
    isHomogeneous_fst := fun k v =>
      (isHomogeneous_X ℂ _).mul (((C k.1).isHomogeneous_fst k.2.1 v).rename_isHomogeneous)
    isHomogeneous_snd := fun k v =>
      (isHomogeneous_X ℂ _).mul (((C k.1).isHomogeneous_snd k.2.1 v).rename_isHomogeneous)
    exists_ne_zero := ?_
    exists_mem := ?_
    isCrossingAt := ?_ }, ?_⟩
  · rintro y ⟨l, hl, hl'⟩
    obtain ⟨k, ⟨v, hv⟩, w, hw⟩ := (C l).exists_ne_zero _ hl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem hl (C l).isPuncturedCone.zero_notMem)
    exact ⟨⟨l, k, i⟩, ⟨v, by rw [hF]; exact mul_ne_zero hi hv⟩, w,
      by rw [hG]; exact mul_ne_zero hi hw⟩
  · rintro y ⟨l, hl, hl'⟩
    obtain ⟨t, ht, htC⟩ := (C l).exists_mem _ hl
    exact ⟨t, ht, (hover l y hl hl' t).2 htC⟩
  · rintro y ⟨l, hl, hl'⟩
    obtain ⟨s, h, hh, ⟨r, g, hg, hgC, hs⟩, hZ⟩ := (C l).isCrossingAt _ hl
    let P : (Fin (Fintype.card (Σ l, Fin (C l).dim)) → ℂ) →L[ℂ] Fin (C l).dim → ℂ :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e ⟨l, i⟩)
    let Q : (Fin (Fintype.card (Σ l, Fin (C l).dim)) → ℂ) →L[ℂ]
        {q : Σ l, Fin (C l).dim // q.1 ≠ l} → ℂ :=
      ContinuousLinearMap.pi fun q => ContinuousLinearMap.proj (e q.1)
    have hQ : ∀ z, Q z = 0 ↔ ∀ l', l' ≠ l → p l' z = 0 := fun z =>
      ⟨fun h l' hl => funext fun i => congrFun h ⟨⟨l', i⟩, hl⟩,
        fun h => funext fun q => congrFun (h q.1.1 q.2) q.1.2⟩
    have hPy : P y ≠ 0 := ne_of_mem_of_not_mem hl (C l).isPuncturedCone.zero_notMem
    have hD : ∀ᶠ z in 𝓝 y, z ∈ D ↔ P z ∈ (C l).carrier ∧ Q z = 0 := by
      filter_upwards [P.continuous.continuousAt.eventually_ne hPy] with z hz
      constructor
      · rintro ⟨l'', h, h'⟩
        obtain rfl : l = l'' := by_contra fun hne => hz (h' l hne)
        exact ⟨h, (hQ z).2 h'⟩
      · exact fun h => ⟨l, h.1, (hQ z).1 h.2⟩
    refine ⟨s, fun k z => h k (P z), fun k => (hh k).comp y P.contDiff.contDiffAt,
      isTransverseAt_of_equation (g := fun z => (g (P z), Q z))
        ((hg.comp y P.contDiff.contDiffAt).prodMk Q.contDiff.contDiffAt) ?_ fun a b => ?_, ?_⟩
    · filter_upwards [hD, P.continuous.continuousAt.eventually hgC] with z hz hzC
      rw [hz, hzC, Prod.mk_eq_zero]
    · obtain ⟨v, hv, hvb⟩ := hs a.1 b
      obtain ⟨w, hw⟩ := hsurj fun l' => if h : l' = l then h ▸ v else fun i => a.2 ⟨⟨l', i⟩, h⟩
      have hPw : P w = v := (hw l).trans (dif_pos rfl)
      have hQw : Q w = a.2 := funext fun q =>
        (congrFun (hw q.1.1) q.1.2).trans (by rw [dif_neg q.2])
      refine ⟨w, ?_, fun k hk => ?_⟩
      · have h1 : HasFDerivAt (fun z => (g (P z), Q z)) (((fderiv ℂ g (P y)).comp P).prod Q) y :=
          ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp y P.hasFDerivAt).prodMk Q.hasFDerivAt
        rw [h1.fderiv]
        exact Prod.ext ((congrArg _ hPw).trans hv) hQw
      · have h1 : HasFDerivAt (fun z => h k (P z)) ((fderiv ℂ (h k) (P y)).comp P) y :=
          ((hh k).differentiableAt one_ne_zero).hasFDerivAt.comp y P.hasFDerivAt
        rw [h1.fderiv]
        exact (congrArg _ hPw).trans (hvb k hk)
    · filter_upwards [hD, P.continuous.continuousAt.eventually hZ] with z hz hzZ hzD
      have hzD' := hz.1 hzD
      refine Iff.trans ?_ (hzZ hzD'.1)
      exact exists_congr fun t => and_congr_right fun _ => hover l z hzD'.1 ((hQ z).1 hzD'.2) t
  · intro l x hx t ht
    obtain ⟨y, hy⟩ := hsurj (Function.update 0 l x)
    obtain rfl : p l y = x := by rw [hy, Function.update_self]
    have hl' : ∀ l', l' ≠ l → p l' y = 0 := fun l' hl => by
      rw [hy, Function.update_of_ne hl, Pi.zero_apply]
    exact ⟨y, ⟨l, hx, hl'⟩, (hover l y hx hl' t).2 ht⟩

/-- **The smooth projective variety of a covering cone.**  The members of `T` that belong to the
points of the cone are the values of a regular map on a smooth projective variety, and the preimage
of `Z` is a divisor with normal crossings. -/
theorem exists_smoothProjectiveVariety (C : ConeCover T Z) :
    ∃ (S : SmoothProjectiveVariety) (g : S.points → T), IsRegularPairMap _ _ g ∧ Continuous g ∧
      (∀ t : T, ∀ x ∈ C.carrier, C.IsOver x t → t ∈ Set.range g) ∧
      ∀ A ∈ coframeSpace S.points, IsCrossingAt (coframeSpace S.points)
        (coframeSpace {W | ∃ h : W ∈ S.points, (g ⟨W, h⟩).1 ∈ Z}) A := by
  have hC := C.isPuncturedCone
  obtain ⟨g, hg, hgc, hgt⟩ := exists_isRegularPairMap_conePoints C.isHomogeneous_fst
    C.isHomogeneous_snd C.exists_ne_zero C.exists_mem
  refine ⟨⟨C.dim, 1, 0, conePoints C.carrier, isZariskiClosedPair_conePoints hC C.isZariskiClosed,
    isNonsingularPair_conePoints hC fun x hx => (C.isCrossingAt x hx).isSubmanifoldAt⟩, g, hg, hgc,
    fun t x hx ht => ?_, fun A hA => ?_⟩
  · obtain ⟨s, φ, hφ, rfl⟩ := exists_mem_conePoints hC hx
    exact ⟨s, Subtype.ext (hgt s φ hφ t ht)⟩
  · let P : (Fin 1 ⊕ Fin 0 → Fin C.dim → ℂ) →L[ℂ] Fin C.dim → ℂ :=
      ContinuousLinearMap.proj (Sum.inl 0)
    have hP : coframeSpace (conePoints C.carrier) = P ⁻¹' C.carrier :=
      Set.ext (mem_coframeSpace_conePoints_iff hC)
    obtain ⟨s, f, hf, hfC, hfD⟩ :=
      (C.isCrossingAt _ ((mem_coframeSpace_conePoints_iff hC A).1 hA)).preimage (P := P)
        fun x => ⟨fun _ => x, rfl⟩
    refine ⟨s, f, hf, hP ▸ hfC, hfD.mono fun B hB hBC => Iff.trans ?_ (hB (hP ▸ hBC))⟩
    have hrow : homogeneousCoord (rowForm (B ∘ Sum.inl)) = P B := homogeneousCoord_rowForm _
    constructor
    · rintro ⟨W, ⟨hW, hWZ⟩, hB₁, -⟩
      obtain ⟨t, -, ht⟩ := C.exists_mem _ (hW _ hB₁)
      rw [hgt ⟨W, hW⟩ _ hB₁ t ht] at hWZ
      exact ⟨t, hWZ, hrow ▸ ht⟩
    · rintro ⟨t, htZ, ht⟩
      obtain ⟨W, hW, hB₁, hB₂⟩ := hBC
      exact ⟨W, ⟨hW, (hgt ⟨W, hW⟩ _ hB₁ t (hrow.symm ▸ ht)).symm ▸ htZ⟩, hB₁, hB₂⟩

end ConeCover

end FurtherNotions.WeightFiltration
