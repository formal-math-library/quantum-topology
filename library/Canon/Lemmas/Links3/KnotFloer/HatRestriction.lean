/-
The elements of the complexes of a knot that are killed by the variable.
-/
import Canon.FloerAnalysis.HatSurgeryComplex

/-!
# The part of a quotient complex of a knot complex that `U` kills

Let `S` be a region of the plane that is closed upwards, and let `S'` consist of the levels
`(i, j)` in `S` for which `(i - 1, j - 1)` is not in `S`.  The basis elements with level in `S'`
span the kernel of `U` on the quotient complex `C{S}` of a knot complex `C`, and so they span a
subcomplex of it, which is `C{S'}`.  An equivariant chain map from `C{S}` to `C{T}` maps the kernel
of `U` to the kernel of `U`, and so it restricts to a chain map from `C{S'}` to `C{T'}`.

* `Published3.KnotFloer.IsHatRegion S S'`: the relation between `S` and `S'`.
* `Published3.KnotFloer.isHatRegion_column`, `Published3.KnotFloer.isHatRegion_hookRegion`: it holds
  for the regions of the complexes `B⁺` and `B̂`, and for those of `A⁺ₛ` and `Âₛ`.
* `Published3.KnotFloer.hatRestriction f`: the map from `C{S'}` to `C{T'}` that a map `f` from
  `C{S}` to `C{T}` induces.
* `Published3.KnotFloer.isGradedChainMap_hatRestriction`: it is a chain map if `f` is.
-/

noncomputable section

namespace Published3.KnotFloer

open _root_.KnotFloer FloerAnalysis Finsupp

variable {G : Type*} {C : KnotComplex G} {S S' T T' : Set (ℤ × ℤ)}

/-- The set `S'` consists of the levels `(i, j)` in `S` for which `(i - 1, j - 1)` is not in `S`. -/
def IsHatRegion (S S' : Set (ℤ × ℤ)) : Prop :=
  ∀ i j : ℤ, (i, j) ∈ S' ↔ (i, j) ∈ S ∧ (i - 1, j - 1) ∉ S

/-- The region `i = 0` is the part of `i ≥ 0` that the variable moves out. -/
theorem isHatRegion_column : IsHatRegion bRegion {p | p.1 = 0} := fun i j => by
  simp only [bRegion, Set.mem_ofPred_eq]
  omega

/-- The region `max (i, j - s) = 0` is the part of `max (i, j - s) ≥ 0` that the variable moves
out. -/
theorem isHatRegion_hookRegion (s : ℤ) : IsHatRegion (aRegion s) (hookRegion s) := fun i j => by
  simp only [hookRegion, aRegion, Set.mem_ofPred_eq]
  omega

/-- For a region closed upwards the levels that the variable moves out of it are a convex set. -/
theorem IsHatRegion.ordConnected (h : IsHatRegion S S') (hS : IsUpperSet S) : S'.OrdConnected := by
  refine ⟨fun x hx y hy z hz => (h z.1 z.2).2 ⟨hS hz.1 ((h x.1 x.2).1 hx).1, fun hz' => ?_⟩⟩
  exact ((h y.1 y.2).1 hy).2 (hS (show (z.1 - 1, z.2 - 1) ≤ (y.1 - 1, y.2 - 1) from
    ⟨Int.sub_le_sub_right hz.2.1 1, Int.sub_le_sub_right hz.2.2 1⟩) hz')

/-- The map from `C{S'}` to `C{T'}` induced by a map from `C{S}` to `C{T}`: the basis elements with
level in `S'` are among those of `C{S}`, and the basis elements outside `T'` are dropped from the
values. -/
def hatRestriction {A : G → ℤ} (S' T' : Set (ℤ × ℤ))
    (f : (regionBasis A S →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis A T →₀ ZMod 2)) :
    (regionBasis A S' →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis A T' →₀ ZMod 2) :=
  projection LinearMap.id _ _ ∘ₗ f ∘ₗ projection LinearMap.id _ _

/-- The coefficients of a vector after the identity projection. -/
theorem projection_id_apply (P Q : Set (G × ℤ)) (v : P →₀ ZMod 2) (q : Q) :
    projection LinearMap.id P Q v q = mapDomain Subtype.val v q.1 :=
  rfl

/-- The coefficient at a basis element of both spaces is kept. -/
theorem projection_id_apply_of_mem (P Q : Set (G × ℤ)) (v : P →₀ ZMod 2) (q : Q) (h : q.1 ∈ P) :
    projection LinearMap.id P Q v q = v ⟨q.1, h⟩ :=
  mapDomain_apply Subtype.val_injective v ⟨q.1, h⟩

/-- The coefficient at a basis element that is new is zero. -/
theorem projection_id_apply_of_notMem (P Q : Set (G × ℤ)) (v : P →₀ ZMod 2) (q : Q)
    (h : q.1 ∉ P) : projection LinearMap.id P Q v q = 0 := by
  rw [projection_id_apply]
  exact mapDomain_of_notMem_range v q.1 fun ⟨p, hp⟩ => h (hp ▸ p.2)

/-- The coefficients of the value of a restricted map at a basis element. -/
theorem hatRestriction_apply_single {A : G → ℤ}
    (f : (regionBasis A S →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis A T →₀ ZMod 2))
    (p : regionBasis A S') (hp : p.1 ∈ regionBasis A S) (q : regionBasis A T')
    (hq : q.1 ∈ regionBasis A T) :
    hatRestriction S' T' f (single p 1) q = f (single ⟨p.1, hp⟩ 1) ⟨q.1, hq⟩ := by
  refine (projection_id_apply_of_mem _ _ _ q hq).trans ?_
  refine congrArg (fun v => f v ⟨q.1, hq⟩) (Finsupp.ext fun r => ?_)
  rw [projection_apply_single, LinearMap.id_apply]
  exact single_apply_left Subtype.val_injective (⟨p.1, hp⟩ : regionBasis A S) r 1

/-- On a quotient complex the variable moves the coefficient of `[x, a + 1]` to `[x, a]`. -/
theorem region_U_apply (hS : IsUpperSet S) (v : (region C S hS.ordConnected).Chain) (x : G) (a : ℤ)
    (h : (x, a) ∈ regionBasis C.alexander S) :
    (region C S hS.ordConnected).U v ⟨(x, a), h⟩ = mapDomain Subtype.val v (x, a + 1) := by
  have hinj : Function.Injective fun p : G × ℤ => (p.1, p.2 - 1) := fun p q hpq => by
    simp only [Prod.mk.injEq, sub_left_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  have h1 := mapDomain_apply hinj (mapDomain Subtype.val v) (x, a + 1)
  simp only [add_sub_cancel_right] at h1
  exact h1

section Hat

variable (hS : IsUpperSet S) (hS' : IsHatRegion S S')
include hS'

/-- The basis elements with level in `S'` are basis elements of `C{S}`. -/
theorem IsHatRegion.regionBasis_subset (A : G → ℤ) : regionBasis A S' ⊆ regionBasis A S :=
  fun p hp => ((hS' p.2 (p.2 + A p.1)).1 hp).1

/-- The variable moves a basis element with level in `S'` out of `S`. -/
theorem IsHatRegion.notMem_regionBasis {A : G → ℤ} {x : G} {a : ℤ}
    (h : (x, a + 1) ∈ regionBasis A S') : (x, a) ∉ regionBasis A S := fun h1 => by
  refine ((hS' (a + 1) (a + 1 + A x)).1 h).2 ?_
  have h2 : a + 1 + A x - 1 = a + A x := by ring
  rw [h2, add_sub_cancel_right]
  exact h1

/-- The variable kills the chains of `C{S'}`. -/
theorem IsHatRegion.U_projection (v : regionBasis C.alexander S' →₀ ZMod 2) :
    (region C S hS.ordConnected).U (projection LinearMap.id _ _ v) = 0 := by
  refine Finsupp.ext fun ⟨⟨x, a⟩, h⟩ => ?_
  rw [region_U_apply hS _ x a h, Finsupp.zero_apply]
  by_cases h1 : (x, a + 1) ∈ regionBasis C.alexander S
  · have h2 : (x, a + 1) ∉ regionBasis C.alexander S' := fun h2 => hS'.notMem_regionBasis h2 h
    exact (mapDomain_apply Subtype.val_injective _ (⟨(x, a + 1), h1⟩ : regionBasis _ S)).trans
      (projection_id_apply_of_notMem _ _ v ⟨(x, a + 1), h1⟩ h2)
  · exact mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ => h1 (hp ▸ p.2)

/-- A chain of `C{S}` that the variable kills is a chain of `C{S'}`. -/
theorem IsHatRegion.projection_projection (v : (region C S hS.ordConnected).Chain)
    (hv : (region C S hS.ordConnected).U v = 0) :
    projection LinearMap.id (regionBasis C.alexander S') (regionBasis C.alexander S)
      (projection LinearMap.id _ _ v) = v := by
  refine Finsupp.ext fun ⟨⟨x, a⟩, h⟩ => ?_
  by_cases h1 : (x, a) ∈ regionBasis C.alexander S'
  · exact (projection_id_apply_of_mem _ _ _ ⟨(x, a), h⟩ h1).trans
      (projection_id_apply_of_mem _ _ v ⟨(x, a), h1⟩ h)
  · rw [projection_id_apply_of_notMem _ _ _ _ h1]
    have h2 : (x, a - 1) ∈ regionBasis C.alexander S := by
      by_contra h2
      refine h1 ((hS' a (a + C.alexander x)).2 ⟨h, fun h3 => h2 ?_⟩)
      have h4 : a - 1 + C.alexander x = a + C.alexander x - 1 := by ring
      show (a - 1, a - 1 + C.alexander x) ∈ S
      rwa [h4]
    have h3 := region_U_apply hS v x (a - 1) h2
    rw [hv, Finsupp.zero_apply, sub_add_cancel] at h3
    exact h3.trans (mapDomain_apply Subtype.val_injective v ⟨(x, a), h⟩)

/-- The chains of `C{S'}` are a subspace of those of `C{S}`. -/
theorem IsHatRegion.projection_injective (A : G → ℤ) (v : regionBasis A S' →₀ ZMod 2) :
    projection LinearMap.id (regionBasis A S) (regionBasis A S')
      (projection LinearMap.id _ _ v) = v :=
  Finsupp.ext fun p => (projection_id_apply_of_mem _ _ _ p (hS'.regionBasis_subset A p.2)).trans
    (projection_id_apply_of_mem _ _ v ⟨p.1, hS'.regionBasis_subset A p.2⟩ p.2)

/-- The complex `C{S'}` is a subcomplex of `C{S}`. -/
theorem IsHatRegion.projection_comp_differential :
    projection LinearMap.id _ _ ∘ₗ (region C S' (hS'.ordConnected hS)).differential =
      (region C S hS.ordConnected).differential ∘ₗ projection LinearMap.id _ _ := by
  rw [projection_comp _ _ _ _ _ (fun p hp q hq r hr => or_iff_not_and_not.2 fun hh => ?_),
    projection_comp _ _ _ _ _ (fun p hp q hq r hr => Or.inl ?_), LinearMap.id_comp,
    LinearMap.comp_id]
  · rw [LinearMap.id_apply]
    exact single_eq_of_ne fun e => hq (e ▸ hS'.regionBasis_subset C.alexander hp)
  · obtain ⟨h₁, h₂⟩ := hh
    rw [LinearMap.id_apply] at h₂
    obtain rfl := (Finsupp.single_apply_ne_zero.1 h₂).1
    have h := (C.mem_support_infinityDifferential (mem_support_iff.2 h₁)).1
    refine hq ((hS' _ _).2 ⟨hr, fun h3 => ((hS' _ _).1 hp).2 (hS ?_ h3)⟩)
    exact ⟨Int.sub_le_sub_right h.1 1, Int.sub_le_sub_right h.2 1⟩

/-- The variable is zero on the complex `C{S'}`. -/
theorem IsHatRegion.U_eq_zero : (region C S' (hS'.ordConnected hS)).U = 0 := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [← smul_single_one p c, map_smul, LinearMap.zero_apply]
  refine (congrArg (c • ·) (Finsupp.ext fun q => ?_)).trans (smul_zero c)
  rw [projection_apply_single, Finsupp.zero_apply]
  simp only [infinityShift, lmapDomain_apply, mapDomain_single]
  refine single_eq_of_ne fun h => ?_
  obtain ⟨⟨x, a⟩, hp⟩ := p
  obtain ⟨⟨y, b⟩, hq⟩ := q
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hS'.notMem_regionBasis (A := C.alexander) (a := a - 1) (by rwa [sub_add_cancel])
    (hS'.regionBasis_subset C.alexander hq)

variable (hT : IsUpperSet T) (hT' : IsHatRegion T T') {c : ℤ}
  {f : (region C S hS.ordConnected).Chain →ₗ[ZMod 2] (region C T hT.ordConnected).Chain}
include hT'

/-- The map induced by an equivariant map is its restriction. -/
theorem IsHatRegion.projection_hatRestriction
    (hf : IsGradedChainMap (region C S hS.ordConnected) (region C T hT.ordConnected) c f)
    (v : regionBasis C.alexander S' →₀ ZMod 2) :
    projection LinearMap.id _ _ (hatRestriction S' T' f v) =
      f (projection LinearMap.id _ _ v) := by
  refine hT'.projection_projection hT _ ((LinearMap.congr_fun hf.2.1 _).symm.trans ?_)
  rw [LinearMap.comp_apply, hS'.U_projection hS, map_zero]

/-- The restriction of a graded equivariant chain map is one. -/
theorem isGradedChainMap_hatRestriction
    (hf : IsGradedChainMap (region C S hS.ordConnected) (region C T hT.ordConnected) c f) :
    IsGradedChainMap (region C S' (hS'.ordConnected hS)) (region C T' (hT'.ordConnected hT)) c
      (hatRestriction S' T' f) := by
  refine ⟨LinearMap.ext fun v => ?_, ?_, fun p q hq => ?_⟩
  · have h1 := LinearMap.congr_fun (hS'.projection_comp_differential hS (C := C)) v
    have h2 := LinearMap.congr_fun (hT'.projection_comp_differential hT (C := C))
      (hatRestriction S' T' f v)
    have h3 := LinearMap.congr_fun hf.1 (projection LinearMap.id _ _ v)
    simp only [LinearMap.comp_apply] at h1 h2 h3 ⊢
    rw [← hT'.projection_injective C.alexander (hatRestriction S' T' f _),
      hS'.projection_hatRestriction hS hT hT' hf, h1, h3,
      ← hS'.projection_hatRestriction hS hT hT' hf, ← h2, hT'.projection_injective]
  · rw [hS'.U_eq_zero hS, hT'.U_eq_zero hT, LinearMap.comp_zero, LinearMap.zero_comp]
  · have hp := hS'.regionBasis_subset C.alexander p.2
    have h1 : projection LinearMap.id (regionBasis C.alexander S') (regionBasis C.alexander S)
        (single p 1) = single ⟨p.1, hp⟩ 1 := by
      refine Finsupp.ext fun r => ?_
      rw [projection_apply_single, LinearMap.id_apply]
      exact (single_apply_left Subtype.val_injective (⟨p.1, hp⟩ : regionBasis _ S) r 1)
    have hq' := hT'.regionBasis_subset C.alexander q.2
    have h2 := hf.2.2 ⟨p.1, hp⟩ ⟨q.1, hq'⟩ (by
      rw [mem_support_iff] at hq ⊢
      rwa [← h1, ← projection_id_apply_of_mem _ (regionBasis C.alexander T') _ q hq'])
    exact h2

end Hat

end Published3.KnotFloer
