/-
The quantum degree of the composite along a schedule.
-/
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Lasagna.GlTwo.Coned.Surface
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Heights
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Schedules
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.SlabEuler

/-!
# Degrees of composites

The pieces of a schedule fill a surface, cut at the heights of the insertions: each slab lies
under the next piece and meets it in a level, along which both have collars.  So the Euler
characteristics of the slabs add up to that of the cut surface, and by this the composite raises
the quantum degree.

## Main definitions and results

* `CappedSystem.foldSurface`: the pieces of a schedule.
* `CappedSystem.exists_collar_foldSurface`: its collar at the bottom.
* `CappedSystem.fold_mem_part`: the degree of a composite.
* `ConedSurface.fold_one_mem_part`: for a coned surface the degree rises by the characteristic of
  the surface cut at the heights of the insertions.
-/

open Set Filter Topology Function AlgebraicTopology Manifold

noncomputable section

namespace AlgebraicTopology

/-- A clopen part of a space of finite type is of finite type. -/
theorem IsHomologyFinite.of_isClopen {X : Type} [TopologicalSpace X] {A : Set X} {N : ℕ}
    (hX : IsHomologyFinite X N) (hA : IsClopen A) : IsHomologyFinite A N := by
  have : IsEmpty ↥(A ∩ Aᶜ) := ⟨fun z => z.2.2 z.2.1⟩
  refine IsHomologyFinite.left_of_cover (V := Aᶜ) ?_ hX
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le N))
  rw [hA.isOpen.interior_eq, hA.compl.isOpen.interior_eq, union_compl_self]

/-- The characteristic is additive over a clopen part and its complement. -/
theorem exists_isHomologyFinite_of_isClopen {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsClopen A) {m n : ℕ} (hm : IsHomologyFinite A m) (hn : IsHomologyFinite ↥Aᶜ n) :
    (∃ N, IsHomologyFinite X N) ∧
      eulerCharacteristic X = eulerCharacteristic A + eulerCharacteristic ↥Aᶜ := by
  have : IsEmpty ↥(A ∩ Aᶜ) := ⟨fun z => z.2.2 z.2.1⟩
  obtain ⟨h1, h2⟩ := IsHomologyFinite.union_of_isOpen hA.isOpen hA.compl.isOpen
    (hm.mono (le_max_left m n)) (hn.mono (le_max_right m n))
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le _))
  let e : ↥(A ∪ Aᶜ) ≃ₜ X :=
    (Homeomorph.setCongr (union_compl_self A)).trans (Homeomorph.Set.univ X)
  refine ⟨⟨_, h1.of_homeomorph e⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph e, h2,
    eulerCharacteristic_of_isEmpty (X := ↥(A ∩ Aᶜ)), sub_zero]

end AlgebraicTopology

namespace Lasagna.GlTwo

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι) {p : P} {a : ι → ℝ}

/-- The slabs of the schedule `l` from the set `J` at the height `t` up to the height `τ`. -/
def foldSurface (p : P) (a : ι → ℝ) : Finset ι → ℝ → List ι → ℝ → Set (R3 × ℝ)
  | J, t, [], τ => (X.family J).between p t τ
  | J, t, i :: l, τ =>
    (X.family J).between p t (a i) ∪ foldSurface p a (J.erase i) (a i) l τ

theorem snd_mem_Icc_of_mem_foldSurface : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ},
    X.IsSchedule p a J t l τ → ∀ z ∈ X.foldSurface p a J t l τ, z.2 ∈ Icc t τ
  | _, _, [], _, _, _, hz => hz.2
  | _, _, _ :: _, _, hs, z, hz => by
    have hle := hs.2.2.2.2.2.le_finish
    rcases hz with hz | hz
    · exact ⟨hz.2.1, hz.2.2.trans hle⟩
    · have h := snd_mem_Icc_of_mem_foldSurface hs.2.2.2.2.2 z hz
      exact ⟨hs.2.1.trans h.1, h.2⟩

/-- The first level lies in the surface. -/
theorem mem_foldSurface_start : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ},
    X.IsSchedule p a J t l τ → ∀ {x : R3}, ((p, t), x) ∈ (X.family J).carrier →
      (x, t) ∈ X.foldSurface p a J t l τ
  | _, _, [], _, hs, _, hx => ⟨hx, le_rfl, hs.2.1⟩
  | _, _, _ :: _, _, hs, _, hx => Or.inl ⟨hx, le_rfl, hs.2.1⟩

/-- Above the point the family with it lies in the family without it. -/
theorem levelSet_subset_erase {J : Finset ι} {q : P × ℝ} {i : ι} (hi : i ∈ J)
    (hq : q ∈ (X.family J).dom) (hd : q ∈ (X.sect i).dom) :
    (X.family J).levelSet q ⊆ (X.family (J.erase i)).levelSet q := fun x hx =>
  ((X.isUnion' J i hi).carrier q ⟨hq, hd⟩ x).2 (Or.inl hx)

theorem isOpenEmbedding_levelSet_erase {J : Finset ι} {q : P × ℝ} {i : ι} (hi : i ∈ J)
    (hq : q ∈ (X.family J).dom) (hd : q ∈ (X.sect i).dom) :
    IsOpenEmbedding (Set.inclusion (X.levelSet_subset_erase hi hq hd)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  have : CompactSpace ((X.sect i).levelSet q) :=
    (X.sect_regular' i q hd).exists_isHomologyFinite_levelSet.1
  have hK : IsClosed ((X.sect i).levelSet q) :=
    (isCompact_iff_compactSpace.2 this).isClosed
  have e : range (Set.inclusion (X.levelSet_subset_erase hi hq hd)) =
      Subtype.val ⁻¹' ((X.sect i).levelSet q)ᶜ := by
    rw [range_inclusion]
    ext x
    refine ⟨fun h => (X.isUnion' J i hi).disjoint q ⟨hq, hd⟩ x h, fun h => ?_⟩
    exact (((X.isUnion' J i hi).carrier q ⟨hq, hd⟩ x).1 x.2).resolve_right h
  rw [e]
  exact hK.isOpen_compl.preimage continuous_subtype_val

theorem isCompact_foldSurface : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ},
    X.IsSchedule p a J t l τ → IsCompact (X.foldSurface p a J t l τ)
  | _, _, [], _, hs => LevelFamily.isCompact_between fun _ h =>
    X.mem_dom_of_between hs.2.2.1.mem (hs.1.symm ▸ hs.2.2.2.mem) h.1 h.2
  | _, _, _ :: _, _, hs => (LevelFamily.isCompact_between fun _ h =>
      X.mem_dom_of_between hs.2.2.1.mem hs.2.2.2.1.mem h.1 h.2).union
    (isCompact_foldSurface hs.2.2.2.2.2)

/-- An insertion at the first height adds no slab. -/
theorem foldSurface_cons_self {J : Finset ι} {i : ι} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J (a i) (i :: l) τ) :
    X.foldSurface p a J (a i) (i :: l) τ = X.foldSurface p a (J.erase i) (a i) l τ := by
  refine union_eq_right.2 fun z hz => ?_
  obtain ⟨x, s⟩ := z
  obtain rfl : s = a i := le_antisymm hz.2.2 hz.2.1
  exact X.mem_foldSurface_start hs.2.2.2.2.2
    (X.levelSet_subset_erase hs.1 hs.2.2.1.mem hs.2.2.2.2.1 hz.1)

/-- When all insertions are at the last height the first level is open in the surface. -/
theorem isOpen_level_foldSurface : ∀ {J : Finset ι} {t : ℝ} {l : List ι},
    X.IsSchedule p a J t l t →
      IsOpen {z : X.foldSurface p a J t l t | z.1.1 ∈ (X.family J).levelSet (p, t)}
  | J, t, [], hs => by
    convert isOpen_univ
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨h, h1, h2⟩ := z.2
    simpa [pathPoint, LevelFamily.levelSet, le_antisymm h2 h1] using h
  | J, t, i :: l, hs => by
    obtain rfl : t = a i := le_antisymm hs.2.1 hs.2.2.2.2.2.le_finish
    obtain ⟨hi, -, hJ, -, hd, hs'⟩ := id hs
    have : CompactSpace ((X.sect i).levelSet (p, a i)) :=
      (X.sect_regular' i _ hd).exists_isHomologyFinite_levelSet.1
    have hK : IsClosed ((X.sect i).levelSet (p, a i)) :=
      (isCompact_iff_compactSpace.2 this).isClosed
    let e := Homeomorph.setCongr (X.foldSurface_cons_self hs)
    convert (((isOpen_level_foldSurface hs').preimage e.continuous).inter
      (hK.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val))) using 1
    ext z
    refine ⟨fun h => ⟨X.levelSet_subset_erase hi hJ.mem hd h,
      (X.isUnion' J i hi).disjoint _ ⟨hJ.mem, hd⟩ _ h⟩, fun h => ?_⟩
    exact (((X.isUnion' J i hi).carrier _ ⟨hJ.mem, hd⟩ _).1 h.1).resolve_right h.2

/-- **The surface of a schedule has a collar over its first level.** -/
theorem exists_collar_foldSurface : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ},
    X.IsSchedule p a J t l τ → t < τ →
      ∃ c : EuclideanHalfSpace 1 × (X.family J).levelSet (p, t) → X.foldSurface p a J t l τ,
        IsOpenEmbedding c ∧ ∀ y, (c (halfLineMk 0, y) : R3 × ℝ) = (y.1, t)
  | _, t, [], τ, hs, hlt => hs.2.2.1.isRegular.exists_collar (one_mul 1) (sub_pos.2 hlt)
      fun z hz => ⟨fun h => ⟨h.1, by linarith [h.2.1]⟩,
        fun h => ⟨h.1, by linarith [h.2], by linarith [abs_lt.1 hz]⟩⟩
  | J, t, i :: l, τ, hs, hlt => by
    rcases hs.2.1.eq_or_lt with rfl | hlt'
    · obtain ⟨c, hc, h0⟩ := exists_collar_foldSurface hs.2.2.2.2.2 hlt
      let e := Homeomorph.setCongr (X.foldSurface_cons_self hs).symm
      exact ⟨e ∘ c ∘ Prod.map id (Set.inclusion
          (X.levelSet_subset_erase hs.1 hs.2.2.1.mem hs.2.2.2.2.1)),
        e.isOpenEmbedding.comp (hc.comp (IsOpenEmbedding.id.prodMap
          (X.isOpenEmbedding_levelSet_erase hs.1 hs.2.2.1.mem hs.2.2.2.2.1))), fun y => h0 _⟩
    · refine hs.2.2.1.isRegular.exists_collar (one_mul 1) (sub_pos.2 hlt') fun z hz => ?_
      have hz' := abs_lt.1 hz
      refine ⟨fun h => ?_, fun h => Or.inl ⟨h.1, by linarith [h.2], by linarith⟩⟩
      rcases h with h | h
      · exact ⟨h.1, by linarith [h.2.1]⟩
      · linarith [(X.snd_mem_Icc_of_mem_foldSurface hs.2.2.2.2.2 z h).1]

variable {k : Type} [Field k] (A : SpaceTheory k) {L M : SpaceLink}

/-- A slab between two levels is of finite type and raises the degree by its characteristic. -/
theorem slab_part {J : Finset ι} {s t : ℝ} (hst : s ≤ t) (hs : X.IsLevel J (p, s))
    (ht : X.IsLevel J (p, t)) (hL : (X.family J).IsLevelLink (slabPath p s t 0) L)
    (hM : (X.family J).IsLevelLink (slabPath p s t 1) M) (n q : ℤ) :
    (∃ N, IsHomologyFinite ((X.family J).between p s t) N) ∧
      (A.part L n q).map (A.pathMap (X.isTransversal_slabPath hst hs ht) hL hM n) ≤
        A.part M n (q + eulerCharacteristic ((X.family J).between p s t)) := by
  obtain ⟨S, hS⟩ :=
    LevelFamily.exists_pathCobordism (X.isTransversal_slabPath hst hs ht) hL hM
  have h := A.pathMap_part (X.isTransversal_slabPath hst hs ht) hL hM hS n q
  obtain ⟨hN, he⟩ := LevelFamily.eulerCharacteristic_slab hst hs.isRegular ht.isRegular
    (fun _ hx => X.mem_dom_of_between hs.mem ht.mem hx.1 hx.2)
    (show (X.family J).IsPathCobordism (fun u => (p, s + restProfile u * (t - s))) S by
      rwa [slabPath_eq] at hS)
  exact ⟨hN, he ▸ h⟩

/-- The surface of a schedule is of finite type. -/
theorem exists_isHomologyFinite_foldSurface_nil {J : Finset ι} {t τ : ℝ}
    (hs : X.IsSchedule p a J t [] τ) : ∃ N, IsHomologyFinite (X.foldSurface p a J t [] τ) N := by
  obtain ⟨hJ, hle, ht, hτ⟩ := hs
  subst hJ
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism (X.isTransversal_slabPath hle ht hτ)
    (L := X.link ht) (M := X.link hτ) (by rw [slabPath_zero]; exact X.isLevelLink_link ht)
    (by rw [slabPath_one]; exact X.isLevelLink_link hτ)
  exact (LevelFamily.eulerCharacteristic_slab hle ht.isRegular hτ.isRegular
    (fun _ hx => X.mem_dom_of_between ht.mem hτ.mem hx.1 hx.2)
    (show (X.family ∅).IsPathCobordism (fun u => (p, t + restProfile u * (τ - t))) S by
      rwa [slabPath_eq] at hS)).1

/-- **The characteristic of the surface of a schedule is that of the first slab and of the
rest.** -/
theorem exists_isHomologyFinite_foldSurface_cons {J : Finset ι} {t τ : ℝ} {i : ι} {l : List ι}
    (hs : X.IsSchedule p a J t (i :: l) τ) {N₁ : ℕ}
    (h₁ : IsHomologyFinite ((X.family J).between p t (a i)) N₁)
    (h₂ : ∃ N, IsHomologyFinite (X.foldSurface p a (J.erase i) (a i) l τ) N) :
    (∃ N, IsHomologyFinite (X.foldSurface p a J t (i :: l) τ) N) ∧
      eulerCharacteristic (X.foldSurface p a J t (i :: l) τ) =
        eulerCharacteristic ((X.family J).between p t (a i)) +
          eulerCharacteristic (X.foldSurface p a (J.erase i) (a i) l τ) := by
  obtain ⟨N₂, h₂⟩ := h₂
  obtain ⟨hi, hle, ht, hJ, hd, hs'⟩ := id hs
  rcases hle.eq_or_lt with rfl | hlt
  · obtain ⟨N, -, h0⟩ := LevelFamily.exists_isHomologyFinite_between_self ht.isRegular
    rw [X.foldSurface_cons_self hs, h0, zero_add]
    exact ⟨⟨N₂, h₂⟩, rfl⟩
  set C₁ := (X.family J).between p t (a i)
  set C₂ := X.foldSurface p a (J.erase i) (a i) l τ
  set F := X.foldSurface p a J t (i :: l) τ
  have hF : F = C₁ ∪ C₂ := rfl
  have hK₁ : IsCompact C₁ := LevelFamily.isCompact_between fun _ h =>
    X.mem_dom_of_between ht.mem hJ.mem h.1 h.2
  have hK₂ : IsCompact C₂ := X.isCompact_foldSurface hs'
  have hsub := X.levelSet_subset_erase hi hJ.mem hd
  have hmeet : ∀ z, z ∈ C₁ → z ∈ C₂ → z.2 = a i ∧ z.1 ∈ (X.family J).levelSet (p, a i) :=
    fun z h h' => by
      obtain ⟨x, s⟩ := z
      obtain rfl : s = a i :=
        le_antisymm h.2.2 (X.snd_mem_Icc_of_mem_foldSurface hs' _ h').1
      exact ⟨rfl, h.1⟩
  obtain ⟨hc, N₀, f₀, e₀⟩ := hJ.isRegular.exists_isHomologyFinite_levelSet
  rcases hs'.le_finish.lt_or_eq with hlt' | rfl
  · -- glue along the level
    obtain ⟨c₁, hc₁, h10⟩ := hJ.isRegular.exists_collar (C := C₁) (σ := -1) (by norm_num)
      (sub_pos.2 hlt) fun z hz => ⟨fun h => ⟨h.1, by linarith [h.2.2]⟩,
        fun h => ⟨h.1, by linarith [abs_lt.1 hz], by linarith [h.2]⟩⟩
    obtain ⟨c₂, hc₂, h20⟩ := X.exists_collar_foldSurface hs' hlt'
    have : CompactSpace C₁ := isCompact_iff_compactSpace.1 hK₁
    have : CompactSpace C₂ := isCompact_iff_compactSpace.1 hK₂
    have hglue : ∀ (z : C₁) (w : C₂), Set.inclusion (subset_union_left : C₁ ⊆ F) z =
        Set.inclusion (subset_union_right : C₂ ⊆ F) w ↔
          ∃ y, z = c₁ (halfLineMk 0, y) ∧ w = c₂ (halfLineMk 0, Set.inclusion hsub y) := by
      refine fun z w => ⟨fun h => ?_, ?_⟩
      · have hzw : z.1 = w.1 := congrArg Subtype.val h
        obtain ⟨hs2, hz1⟩ := hmeet z.1 z.2 (hzw ▸ w.2)
        have hz2 : z.1 = (z.1.1, a i) := Prod.ext rfl hs2
        exact ⟨⟨z.1.1, hz1⟩, Subtype.ext (hz2.trans (h10 ⟨z.1.1, hz1⟩).symm),
          Subtype.ext ((hzw.symm.trans hz2).trans (h20 (Set.inclusion hsub ⟨z.1.1, hz1⟩)).symm)⟩
      · rintro ⟨y, rfl, rfl⟩
        exact Subtype.ext ((h10 y).trans (h20 (Set.inclusion hsub y)).symm)
    obtain ⟨h, e⟩ := exists_isHomologyFinite_and_eulerCharacteristic_of_collars hc₁
      (hc₂.comp (IsOpenEmbedding.id.prodMap (X.isOpenEmbedding_levelSet_erase hi hJ.mem hd)))
      (continuous_inclusion _) (continuous_inclusion _) (inclusion_injective _)
      (inclusion_injective _)
      (eq_univ_of_forall fun z => z.2.imp (fun h => ⟨⟨_, h⟩, rfl⟩) fun h => ⟨⟨_, h⟩, rfl⟩)
      hglue h₁ h₂ f₀
    rw [e₀, add_zero] at e
    exact ⟨h, e⟩
  · -- the rest lies at the last height: it is the level and a part apart from the slab
    have hflat : ∀ z ∈ C₂, z.2 = a i := fun z hz => by
      have h := X.snd_mem_Icc_of_mem_foldSurface hs' z hz
      exact le_antisymm h.2 h.1
    set R : Set C₂ := {z | z.1.1 ∈ (X.family J).levelSet (p, a i)}
    have hRclopen : IsClopen R :=
      ⟨(isCompact_iff_compactSpace.2 hc).isClosed.preimage
        (continuous_fst.comp continuous_subtype_val),
        (X.isOpen_level_foldSurface (l := i :: l) ⟨hi, le_rfl, hJ, hJ, hd, hs'⟩).preimage
          (Homeomorph.setCongr (X.foldSurface_cons_self
            ⟨hi, le_rfl, hJ, hJ, hd, hs'⟩).symm).continuous⟩
    let eR : R ≃ₜ (X.family J).levelSet (p, a i) :=
      { toFun := fun z => ⟨z.1.1.1, z.2⟩
        invFun := fun y => ⟨⟨(y.1, a i), X.mem_foldSurface_start hs' (hsub y.2)⟩, y.2⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl (hflat _ z.1.2).symm))
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val)).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _ }
    obtain ⟨-, e₂⟩ := exists_isHomologyFinite_of_isClopen hRclopen (h₂.of_isClopen hRclopen)
      (h₂.of_isClopen hRclopen.compl)
    set T : Set F := {z | z.1 ∈ C₁}
    set I : Set (R3 × ℝ) := (fun z : C₂ => z.1) '' Rᶜ
    have hT : I ⊆ C₂ := image_subset_iff.2 fun z _ => z.2
    have hTc : Tᶜ = Subtype.val ⁻¹' I := by
      ext z
      refine ⟨fun h => ⟨⟨z.1, z.2.resolve_left h⟩, fun hR => h ?_, rfl⟩, ?_⟩
      · obtain ⟨⟨x, s⟩, hz⟩ := z
        obtain rfl : s = a i := hflat _ (hz.resolve_left h)
        exact ⟨hR, hlt.le, le_rfl⟩
      · rintro ⟨w, hw, e⟩ hz
        exact hw (e.symm ▸ (hmeet z.1 hz (e ▸ w.2)).2 : w.1.1 ∈ _)
    have hclosedR : IsClosed I :=
      hK₂.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hRclopen.compl.1
    have hTclopen : IsClopen T :=
      ⟨hK₁.isClosed.preimage continuous_subtype_val,
        isClosed_compl_iff.1 (hTc ▸ hclosedR.preimage continuous_subtype_val)⟩
    let eT : T ≃ₜ C₁ := SingularHomology.subspaceHomeomorph _ subset_union_left fun _ => Iff.rfl
    have hemb : IsEmbedding (fun z : C₂ => z.1) := IsEmbedding.subtypeVal
    let eT' : ↥Tᶜ ≃ₜ ↥Rᶜ :=
      (SingularHomology.subspaceHomeomorph (W := I) _ (hT.trans subset_union_right)
        fun z => Set.ext_iff.1 hTc z).trans (hemb.homeomorphImage Rᶜ).symm
    obtain ⟨h, e⟩ := exists_isHomologyFinite_of_isClopen hTclopen (h₁.of_homeomorph eT.symm)
      ((h₂.of_isClopen hRclopen.compl).of_homeomorph eT'.symm)
    refine ⟨h, ?_⟩
    rw [e, eulerCharacteristic_eq_of_homeomorph eT, eulerCharacteristic_eq_of_homeomorph eT', e₂,
      eulerCharacteristic_eq_of_homeomorph eR, e₀, zero_add]

/-- A comparison at one height keeps the degree. -/
theorem relabel_part {J : Finset ι} {s : ℝ} (hr : (X.family J).IsRegular (p, s))
    (hL : (X.family J).IsLevelLink (p, s) L) (hM : (X.family J).IsLevelLink (p, s) M) (n q : ℤ) :
    (A.part L n q).map (A.relabel hr hL hM n) ≤ A.part M n q := by
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hr.isTransversal_const hL hM
  refine (A.pathMap_part hr.isTransversal_const hL hM hS n q).trans_eq ?_
  have he : S.surface = (X.family J).timeSlab p fun _ => s := by
    rw [Knot.LinkCobordism.surface, hS.1]
    rfl
  obtain ⟨-, -, h0⟩ := LevelFamily.exists_isHomologyFinite_timeSlab hr
  rw [he, h0, add_zero]

variable [FiniteDimensional ℝ P] {A} (B : BallProduct A) (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
  {d : ι → ℤ} (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- **The composite along a schedule raises the degree by the characteristic of its surface.** -/
theorem fold_mem_part (j : ι → ℤ) (hv : ∀ i, v i ∈ A.part _ _ (j i)) :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ} (hs : X.IsSchedule p a J t l τ) {n m : ℤ}
      (e : n + (l.map d).sum = m) {q : ℤ} {x : A.space (X.link hs.start) n},
      x ∈ A.part (X.link hs.start) n q →
      (∃ N, IsHomologyFinite (X.foldSurface p a J t l τ) N) ∧
        X.fold B ha v J t l τ hs e x ∈ A.part (X.link hs.finish) m
          (q + (l.map j).sum + eulerCharacteristic (X.foldSurface p a J t l τ))
  | J, t, [], τ, hs, n, m, e, q, x, hx => by
    refine ⟨X.exists_isHomologyFinite_foldSurface_nil hs, ?_⟩
    obtain ⟨hJ, hle, ht, hτ⟩ := id hs
    subst hJ
    obtain rfl : n = m := by simpa using e
    simp only [fold, LinearMap.comp_apply, SpaceTheory.castDeg_rfl, List.map_nil, List.sum_nil,
      add_zero]
    exact (X.slab_part A hle ht hτ (by rw [slabPath_zero]; exact X.isLevelLink_link ht)
      (by rw [slabPath_one]; exact X.isLevelLink_link hτ) n q).2 ⟨x, hx, rfl⟩
  | J, t, i :: l, τ, hs, n, m, e, q, x, hx => by
    obtain ⟨⟨N, hN⟩, h1⟩ := X.slab_part A hs.2.1 hs.2.2.1 hs.2.2.2.1
      (by rw [slabPath_zero]; exact X.isLevelLink_link hs.2.2.1)
      (by rw [slabPath_one]; exact X.isLevelLink_link hs.2.2.2.1) n q
    have h2 := B.mul_part' (X.isBallSplit hs.1 hs.2.2.2.1 hs.2.2.2.2.1)
      (rfl : n + d i = n + d i) _ _ _ (v i) (h1 ⟨x, hx, rfl⟩) (hv i)
    have h3 := X.relabel_part A (hs.2.2.2.1.erase hs.1 hs.2.2.2.2.1).isRegular
      (X.isLevelLink_insert hs.1 hs.2.2.2.1 hs.2.2.2.2.1)
      (X.isLevelLink_link (hs.2.2.2.1.erase hs.1 hs.2.2.2.2.1)) (n + d i) _ ⟨_, h2, rfl⟩
    obtain ⟨hN', h4⟩ := fold_mem_part j hv hs.2.2.2.2.2 (n := n + d i) (m := m)
      (by simpa [add_assoc] using e) h3
    obtain ⟨hN'', hχ⟩ := X.exists_isHomologyFinite_foldSurface_cons hs hN hN'
    refine ⟨hN'', ?_⟩
    convert h4 using 2
    · rw [hχ, List.map_cons, List.sum_cons]
      ring
    · simp [fold, ins]
      rfl

end CappedSystem

namespace ConedSurface

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  [Fintype ι] (X : ConedSurface P ι) {p : P} {a : ι → ℝ}

/-- The surface up to the height `τ`, cut in the ball of each point at the height `a i`. -/
def cutSurface (p : P) (a : ι → ℝ) (τ : ℝ) : Set (R3 × ℝ) :=
  {z | timePoint p z ∈ X.carrier ∧ z.2 ≤ τ ∧
    ∀ i, ¬(dist z (X.centre i p) < X.eta p ∧ z.2 < a i)}

/-- The pieces of a schedule of a coned surface. -/
theorem mem_foldSurface_iff : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ},
    X.toCapped.IsSchedule p a J t l τ → ∀ z,
      (z ∈ X.toCapped.foldSurface p a J t l τ ↔ timePoint p z ∈ X.carrier ∧ z.2 ∈ Icc t τ ∧
        ∀ j ∈ J, dist z (X.centre j p) < X.eta p → a j ≤ z.2)
  | _, _, [], _, hs, z => by
    obtain ⟨rfl, -⟩ := hs
    exact ⟨fun h => ⟨h.1.1, h.2, fun j hj => absurd hj (Finset.notMem_empty j)⟩,
      fun h => ⟨⟨h.1, fun j hj => absurd hj (Finset.notMem_empty j)⟩, h.2.1⟩⟩
  | J, t, i :: l, τ, hs, z => by
    have ih := mem_foldSurface_iff hs.2.2.2.2.2 z
    have hle := hs.2.2.2.2.2.le_finish
    constructor
    · rintro (h | h)
      · exact ⟨h.1.1, ⟨h.2.1, h.2.2.trans hle⟩,
          fun j hj hd => absurd (h.1.2 j hj) (not_le.2 hd)⟩
      · obtain ⟨h1, h2, h3⟩ := ih.1 h
        refine ⟨h1, ⟨hs.2.1.trans h2.1, h2.2⟩, fun j hj hd => ?_⟩
        by_cases hji : j = i
        · exact hji ▸ h2.1
        · exact h3 j (Finset.mem_erase.2 ⟨hji, hj⟩) hd
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_ge z.2 (a i) with h | h
      · refine Or.inl ⟨⟨h1, fun j hj => not_lt.1 fun hd => ?_⟩, h2.1, h.le⟩
        have h4 := h3 j hj hd
        by_cases hji : j = i
        · exact absurd (hji ▸ h4) (not_le.2 h)
        · exact absurd ((hs.2.2.2.2.2.le_height j ((hs.2.2.2.2.2.mem_iff j).2
            (Finset.mem_erase.2 ⟨hji, hj⟩))).trans h4) (not_le.2 h)
      · exact Or.inr (ih.2 ⟨h1, ⟨h, h2.2⟩, fun j hj => h3 j (Finset.mem_of_mem_erase hj)⟩)

/-- **The degree of the value of a coned surface.**  A run on the class of the empty link lands in
the sum of the degrees of the classes and the characteristic of the cut surface. -/
theorem fold_one_mem_part [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k}
    (B : BallProduct A)
    (ha : ∀ i, (p, a i) ∈ (X.toCapped.sect i).dom) {d j : ι → ℤ}
    (v : ∀ i, A.space (X.toCapped.sectLink (ha i)) (d i)) (hv : ∀ i, v i ∈ A.part _ _ (j i))
    {t τ : ℝ} {l : List ι} (hs : X.toCapped.IsSchedule p a Finset.univ t l τ)
    (he : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.toCapped.family Finset.univ).carrier)
    (h0 : (X.toCapped.link hs.start).1 = 0) {m : ℤ} (e : 0 + (l.map d).sum = m) :
    X.toCapped.fold B ha v Finset.univ t l τ hs e (B.one _ h0) ∈
      A.part (X.toCapped.link hs.finish) m
        ((∑ i, j i) + eulerCharacteristic (X.cutSurface p a τ)) := by
  obtain ⟨-, h⟩ := X.toCapped.fold_mem_part B ha v j hv hs e (B.one_spans' _ h0).1
  have hset : X.toCapped.foldSurface p a Finset.univ t l τ = X.cutSurface p a τ := by
    ext z
    rw [X.mem_foldSurface_iff hs]
    refine ⟨fun h => ⟨h.1, h.2.1.2, fun i hi => absurd (h.2.2 i (Finset.mem_univ i) hi.1)
      (not_le.2 hi.2)⟩, fun h => ⟨h.1, ⟨?_, h.2.1⟩, fun i _ hd => not_lt.1 fun hlt =>
        h.2.2 i ⟨hd, hlt⟩⟩⟩
    exact not_lt.1 fun hlt => he z.2 hlt.le z.1 ⟨h.1, fun i hi => not_lt.1 fun hd =>
      h.2.2 i ⟨hd, hlt.trans_le (hs.le_height i ((hs.mem_iff i).2 hi))⟩⟩
  rwa [zero_add, hset, hs.sum_eq] at h

end ConedSurface

end Lasagna.GlTwo

end
