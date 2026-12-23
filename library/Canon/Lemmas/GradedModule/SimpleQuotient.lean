import Canon.Lemmas.GradedModule.Cokernel
import Canon.Lemmas.GradedModule.SimpleBasic
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.Zorn

/-!
# Homogeneous submodules, quotients and graded simple quotients

Let `𝒜` be a `ℤ`-grading of a ring `A` and `M` a graded `A`-module.

* `GradedModuleCatB.isHomogeneous_iff_component_mem`: a submodule is homogeneous exactly when it
  contains the homogeneous components of its elements. Sums, images and preimages of
  homogeneous submodules are homogeneous (`IsHomogeneous.sup`, `isHomogeneous_sSup`,
  `IsHomogeneous.map`, `IsHomogeneous.comap`).
* `GradedModuleCatB.subObj`, `GradedModuleCatB.quotObj`: a homogeneous submodule and the
  quotient by it, as graded modules, with the inclusion `subObjι`, the quotient map `quotObjπ`
  and the factorisation `quotObjDesc`.
* `GradedModuleCatB.exists_isSimple_quotient`: a nonzero finitely generated graded module has a
  graded simple quotient.
* `GradedModuleCatB.IsSimple.surjective_of_ne_zero`: a nonzero morphism to a graded simple
  module is surjective.
-/

universe u w

open CategoryTheory DirectSum

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Homogeneous

variable {M M' : GradedModuleCatB 𝒜}

/-- A submodule of a graded module is homogeneous exactly when it contains the homogeneous
components of its elements. -/
theorem isHomogeneous_iff_component_mem (N : Submodule A M) :
    M.IsHomogeneous N ↔ ∀ n, ∀ x ∈ N, GradedModule.component M.isInternal n x ∈ N := by
  constructor
  · intro h n x hx
    refine AddSubgroup.closure_induction (p := fun y _ =>
      GradedModule.component M.isInternal n y ∈ N) ?_ ?_ ?_ ?_ (h x hx)
    · rintro y ⟨hy, m, hym⟩
      by_cases hmn : m = n
      · subst hmn
        rwa [GradedModule.component_of_mem M.isInternal hym]
      · rw [GradedModule.component_of_mem_ne M.isInternal hym hmn]
        exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [map_add]
      exact add_mem hy hz
    · intro y _ hy
      rw [map_neg]
      exact neg_mem hy
  · intro h x hx
    obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.isInternal x
    rw [← hs]
    exact sum_mem fun n _ => AddSubgroup.subset_closure
      ⟨h n x hx, n, GradedModule.component_mem M.isInternal n x⟩

/-- A morphism of graded modules commutes with taking homogeneous components. -/
theorem component_hom_apply (f : M ⟶ M') (n : ℤ) (x : M) :
    GradedModule.component M'.isInternal n (f.1 x) =
      f.1 (GradedModule.component M.isInternal n x) := by
  induction x using GradedModule.induction_of_isInternal M.isInternal with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | homogeneous l x hx =>
    by_cases h : l = n
    · subst h
      rw [GradedModule.component_of_mem M'.isInternal (hom_mem_deg f hx),
        GradedModule.component_of_mem M.isInternal hx]
    · rw [GradedModule.component_of_mem_ne M'.isInternal (hom_mem_deg f hx) h,
        GradedModule.component_of_mem_ne M.isInternal hx h, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The sum of two homogeneous submodules is homogeneous. -/
theorem IsHomogeneous.sup {N₁ N₂ : Submodule A M} (h₁ : M.IsHomogeneous N₁)
    (h₂ : M.IsHomogeneous N₂) : M.IsHomogeneous (N₁ ⊔ N₂) := by
  rw [isHomogeneous_iff_component_mem] at h₁ h₂ ⊢
  intro n x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (h₁ n y hy)) (Submodule.mem_sup_right (h₂ n z hz))

/-- The sum of a family of homogeneous submodules is homogeneous. -/
theorem isHomogeneous_sSup {S : Set (Submodule A M)} (h : ∀ N ∈ S, M.IsHomogeneous N) :
    M.IsHomogeneous (sSup S) := by
  rw [isHomogeneous_iff_component_mem]
  intro n x hx
  rw [sSup_eq_iSup'] at hx ⊢
  refine Submodule.iSup_induction (fun N : S => (N : Submodule A M))
    (motive := fun y => GradedModule.component M.isInternal n y ∈ ⨆ N : S, (N : Submodule A M))
    hx (fun N y hy => ?_) ?_ fun y z hy hz => ?_
  · exact Submodule.mem_iSup_of_mem N
      ((isHomogeneous_iff_component_mem _).1 (h N N.2) n y hy)
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hy hz

/-- The image of a homogeneous submodule under a morphism of graded modules is homogeneous. -/
theorem IsHomogeneous.map (f : M ⟶ M') {N : Submodule A M} (h : M.IsHomogeneous N) :
    M'.IsHomogeneous (N.map f.1) := by
  rw [isHomogeneous_iff_component_mem] at h ⊢
  rintro n _ ⟨x, hx, rfl⟩
  rw [component_hom_apply]
  exact ⟨_, h n x hx, rfl⟩

/-- The preimage of a homogeneous submodule under a morphism of graded modules is
homogeneous. -/
theorem IsHomogeneous.comap (f : M ⟶ M') {N : Submodule A M'} (h : M'.IsHomogeneous N) :
    M.IsHomogeneous (N.comap f.1) := by
  rw [isHomogeneous_iff_component_mem] at h ⊢
  intro n x hx
  rw [Submodule.mem_comap, ← component_hom_apply]
  exact h n _ hx

end Homogeneous


section SubQuot

variable {M : GradedModuleCatB 𝒜} (N : Submodule A M) (hN : M.IsHomogeneous N)

include hN in
/-- A homogeneous submodule is the internal direct sum of its parts in the homogeneous
components. -/
theorem isInternal_comap_subtype :
    IsInternal fun n => (M.deg n).comap N.subtype.toAddMonoidHom := by
  classical
  have hc := (isHomogeneous_iff_component_mem N).1 hN
  let π : ℤ → N →+ N := fun n =>
    { toFun := fun x => ⟨GradedModule.component M.isInternal n (x : M), hc n _ x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  refine IdemModule.isInternal_of_proj _ π
    (fun n x => GradedModule.component_mem M.isInternal n (x : M))
    (fun n x hx => Subtype.ext (GradedModule.component_of_mem M.isInternal hx))
    (fun i j hij x hx => Subtype.ext (GradedModule.component_of_mem_ne M.isInternal hx hij))
    (fun x => ?_)
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.isInternal (x : M)
  refine ⟨s, Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  exact hs

/-- A homogeneous submodule of a graded module, as a graded module: its component of degree
`n` consists of its elements of degree `n`. -/
def subObj : GradedModuleCatB 𝒜 where
  carrier := N
  deg n := (M.deg n).comap N.subtype.toAddMonoidHom
  isInternal := isInternal_comap_subtype N hN
  smul_mem ha hm := M.smul_mem ha hm

/-- The inclusion of a homogeneous submodule into the graded module. -/
def subObjι : subObj N hN ⟶ M :=
  ofLinearMap N.subtype fun _ _ hx => hx

/-- The quotient of a graded module by a homogeneous submodule: its component of degree `n` is
the image of the component of degree `n`. -/
noncomputable def quotObj : GradedModuleCatB 𝒜 where
  carrier := M ⧸ N
  deg := GradedModule.quotientDeg N M.deg
  isInternal := GradedModule.isInternal_quotientDeg M.isInternal N
    ((isHomogeneous_iff_component_mem N).1 hN)
  smul_mem := by
    rintro i j a _ ha ⟨x, hx, rfl⟩
    exact ⟨a • x, M.smul_mem ha hx, rfl⟩

/-- The quotient map onto the quotient by a homogeneous submodule. -/
noncomputable def quotObjπ : M ⟶ quotObj N hN :=
  ofLinearMap N.mkQ fun _ x hx => ⟨x, hx, rfl⟩

/-- A morphism of graded modules that vanishes on a homogeneous submodule factors through the
quotient. -/
noncomputable def quotObjDesc {L : GradedModuleCatB 𝒜} (f : M ⟶ L)
    (hf : N ≤ LinearMap.ker f.1) : quotObj N hN ⟶ L :=
  ofLinearMap (N.liftQ f.1 hf) (by
    rintro n _ ⟨x, hx, rfl⟩
    exact hom_mem_deg f hx)

/-- The factorisation through the quotient composed with the quotient map is the morphism. -/
theorem quotObjπ_desc {L : GradedModuleCatB 𝒜} (f : M ⟶ L) (hf : N ≤ LinearMap.ker f.1) :
    quotObjπ N hN ≫ quotObjDesc N hN f hf = f :=
  hom_ext_apply fun _ => rfl

/-- The quotient map onto the quotient by a homogeneous submodule is surjective. -/
theorem quotObjπ_surjective : Function.Surjective (quotObjπ N hN).1 :=
  Submodule.mkQ_surjective N

/-- The kernel of the quotient map is the submodule. -/
theorem ker_quotObjπ : LinearMap.ker (quotObjπ N hN).1 = N :=
  Submodule.ker_mkQ N

end SubQuot

section Simple

variable {L : GradedModuleCatB 𝒜}

/-- A nonzero morphism to a graded simple module is surjective. -/
theorem IsSimple.surjective_of_ne_zero {M L : GradedModuleCatB 𝒜} (hL : L.IsSimple) (f : M ⟶ L)
    (hf : f ≠ 0) : Function.Surjective f.1 := by
  have hr : L.IsHomogeneous (LinearMap.range f.1) :=
    (isHomogeneous_iff_component_mem _).2 (component_mem_range f)
  rcases hL.2 _ hr with h | h
  · exact (hf (hom_ext (LinearMap.range_eq_bot.1 h))).elim
  · exact LinearMap.range_eq_top.1 h

/-- The quotient of a graded module by a proper homogeneous submodule that is largest among
the proper homogeneous submodules is graded simple. -/
theorem isSimple_quotObj_of_maximal {M : GradedModuleCatB 𝒜} {N : Submodule A M}
    (hN : M.IsHomogeneous N) (hne : N ≠ ⊤)
    (hmax : ∀ K : Submodule A M, M.IsHomogeneous K → K ≠ ⊤ → N ≤ K → K = N) :
    (quotObj N hN).IsSimple := by
  refine ⟨?_, fun K hK => ?_⟩
  · obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
    refine ⟨(quotObjπ N hN).1 x, fun h => hx ?_⟩
    rw [← ker_quotObjπ N hN]
    exact LinearMap.mem_ker.2 h
  · rw [← Submodule.map_comap_eq_of_surjective (quotObjπ_surjective N hN) K]
    by_cases h : K.comap (quotObjπ N hN).1 = ⊤
    · right
      rw [h, Submodule.map_top, LinearMap.range_eq_top.2 (quotObjπ_surjective N hN)]
    · left
      have hle : N ≤ K.comap (quotObjπ N hN).1 := fun x hx => by
        rw [Submodule.mem_comap, show (quotObjπ N hN).1 x = 0 from
          LinearMap.mem_ker.1 ((ker_quotObjπ N hN).symm ▸ hx)]
        exact zero_mem _
      rw [hmax _ (hK.comap (quotObjπ N hN)) h hle, eq_bot_iff, Submodule.map_le_iff_le_comap,
        Submodule.comap_bot, ker_quotObjπ]

/-- A nonzero finitely generated graded module has a graded simple quotient. -/
theorem exists_isSimple_quotient (M : GradedModuleCatB 𝒜) [Module.Finite A M]
    (h0 : ∃ x : M, x ≠ 0) :
    ∃ (L : GradedModuleCatB 𝒜) (π : M ⟶ L), L.IsSimple ∧ Function.Surjective π.1 := by
  have hc : IsCompactElement (⊤ : Submodule A M) :=
    (Submodule.fg_iff_compact ⊤).1 Module.Finite.fg_top
  have hbot : M.IsHomogeneous (⊥ : Submodule A M) ∧ (⊥ : Submodule A M) ≠ ⊤ := by
    obtain ⟨x, hx⟩ := h0
    exact ⟨isHomogeneous_bot, fun h => hx ((Submodule.mem_bot A).1 (h ▸ Submodule.mem_top))⟩
  let S : Set (Submodule A M) := {N | M.IsHomogeneous N ∧ N ≠ ⊤}
  have hub : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hchain y hy
    refine ⟨sSup c, ⟨isHomogeneous_sSup fun K hK => (hcs hK).1, fun h => ?_⟩,
      fun z hz => le_sSup hz⟩
    obtain ⟨K, hK, hle⟩ :=
      (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).1 hc
        c ⟨y, hy⟩ hchain.directedOn h.ge
    exact (hcs hK).2 (top_le_iff.1 hle)
  obtain ⟨N, -, hN⟩ := zorn_le_nonempty₀ S hub ⊥ hbot
  refine ⟨quotObj N hN.1.1, quotObjπ N hN.1.1, ?_, quotObjπ_surjective N hN.1.1⟩
  exact isSimple_quotObj_of_maximal hN.1.1 hN.1.2 fun K hK hKne hle =>
    le_antisymm (hN.2 ⟨hK, hKne⟩ hle) hle

end Simple

end GradedModuleCatB
