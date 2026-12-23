/-
3-manifolds cut along a surface and glued again after any diffeomorphism.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SmoothRegluing
import Canon.Manifold3.MappingTorus

/-!
# Existence of regluings

A closed oriented 3-manifold can be cut along the middle of a smooth collar of a closed surface and
glued again after any diffeomorphism of the surface that keeps the orientation: the complement of
the middle is glued to the product of the surface with the line.

## Main results

* `FurtherProofs.InstantonKnot.IsReglued.compactSpace`: a reglued compact space is compact.
* `FurtherProofs.InstantonKnot.exists_isSmoothlyReglued`: the reglued manifold.
-/

open scoped Manifold ContDiff
open Function Set Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A compact space which is cut along a compact space and glued again is compact. -/
theorem IsReglued.compactSpace {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace S] [CompactSpace Y] {u : S × ℝ → Y} {v : S × ℝ → Z}
    {φ : S ≃ₜ S} {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ) : CompactSpace Z := by
  have h1 : IsCompact (Ψ '' (u '' (univ ×ˢ Ioo (-1) 1))ᶜ) := by
    refine IsCompact.image_of_continuousOn (IsOpen.isClosed_compl
      (h.isOpenEmbedding_source.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))).isCompact
      fun y hy => (h.continuousAt y ?_).continuousWithinAt
    rintro ⟨p, rfl⟩
    exact hy ⟨(p, 0), by simp⟩
  have h2 : IsCompact (v '' (univ ×ˢ Icc (-1) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding_target.continuous
  refine ⟨(h1.union h2).of_isClosed_subset isClosed_univ fun z _ => ?_⟩
  obtain ⟨y, rfl⟩ := Ψ.surjective z
  by_cases hy : y ∈ u '' (univ ×ˢ Ioo (-1) 1)
  · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    rcases le_or_gt t 0 with h0 | h0
    · exact Or.inr ⟨(p, t), ⟨mem_univ _, ht.1.le, ht.2.le⟩, (h.apply_of_nonpos p t h0).symm⟩
    · exact Or.inr ⟨(φ p, t), ⟨mem_univ _, ht.1.le, ht.2.le⟩, (h.apply_of_pos p t h0).symm⟩
  · exact Or.inl ⟨y, hy, rfl⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A closed oriented 3-manifold can be cut along a surface and glued again after any diffeomorphism
that keeps the orientation. -/
theorem exists_isSmoothlyReglued [CompactSpace S] [T2Space S] (oS : Manifold.Orientation (𝓡 2) S)
    (oY : Manifold.Orientation (𝓡 3) Y) {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod Manifold3.realLine).Preserves oY u) {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S}
    (hf : oS.Preserves oS f) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (oZ : Manifold.Orientation (𝓡 3) Z) (v : S × ℝ → Z) (Ψ : Y ≃ Z),
      T2Space Z ∧ CompactSpace Z ∧ IsSmoothlyReglued oY oZ u v f Ψ := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨Y, inferInstance, inferInstance, inferInstance, oY, u, .refl Y, inferInstance,
      inferInstance, ⟨hu, hu, isEmptyElim, isEmptyElim, fun _ _ => continuousAt_id,
        fun _ _ => continuousAt_id⟩, hs, hs,
      fun y _ => (Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph y, fun y _ => oY.preservesAt_id y⟩
  let A : TopologicalSpace.Opens Y := ⟨(range fun p => u (p, 0))ᶜ,
    (isCompact_range (hu.continuous.comp (by fun_prop))).isClosed.isOpen_compl⟩
  let U : TopologicalSpace.Opens (S × ℝ) := ⟨{p | p.2 ≠ 0},
    isOpen_ne_fun continuous_snd continuous_const⟩
  let k : S × ℝ → S × ℝ := fun p => (if p.2 < 0 then p.1 else f.symm p.1, p.2)
  have hk (p : S × ℝ) (hp : p ∈ U) :
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ k p ∧
        (oS.prod Manifold3.realLine).PreservesAt (oS.prod Manifold3.realLine) k p := by
    rcases lt_or_gt_of_ne (show p.2 ≠ 0 from hp) with h | h
    · have h1 : id =ᶠ[𝓝 p] k := by
        filter_upwards [continuous_snd.continuousAt (Iio_mem_nhds h)] with x hx
        exact Prod.ext (if_pos hx).symm rfl
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ) ∞).isLocalDiffeomorph p) h1,
        ((oS.prod Manifold3.realLine).preservesAt_id p).congr_of_eventuallyEq h1⟩
    · have h1 : Prod.map f.symm id =ᶠ[𝓝 p] k := by
        filter_upwards [continuous_snd.continuousAt (Ioi_mem_nhds h)] with x hx
        exact Prod.ext (if_neg (not_lt_of_gt hx)).symm rfl
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((f.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph p) h1,
        (hf.diffeomorph_symm.prodMap Manifold3.realLine.preservesAt_id
          (f.symm.mdifferentiable (by simp)) mdifferentiable_id p).congr_of_eventuallyEq h1⟩
  have hA (x : U) : u (k x) ∈ A := by
    rintro ⟨p, hp⟩
    exact x.2 (congrArg Prod.snd (hu.injective hp)).symm
  let σ : U → A := fun x => ⟨u (k x), hA x⟩
  have hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ fun x : U => u (k x) := fun x =>
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := Y) (IsLocalDiffeomorphAt.comp
      (K := (𝓡 2).prod 𝓘(ℝ)) (P := S × ℝ) (Manifold.isLocalDiffeomorph_subtype_val U x)
        (hk x x.2).1) (hs _)
  have hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ :=
    Manifold.isLocalDiffeomorph_codRestrict_opens hloc A hA
  have hinj : Injective σ := by
    intro x y h
    have h1 : k x = k y := hu.injective (congrArg Subtype.val h)
    have h2 : (x : S × ℝ).2 = (y : S × ℝ).2 := (Prod.mk.inj h1).2
    have h3 := (Prod.mk.inj h1).1
    refine Subtype.ext (Prod.ext ?_ h2)
    by_cases hx : (x : S × ℝ).2 < 0
    · rwa [if_pos hx, if_pos (h2 ▸ hx)] at h3
    · rw [if_neg hx, if_neg (h2 ▸ hx)] at h3
      exact f.symm.injective h3
  have hsep (a : A) (b : S × ℝ) (ha : a ∉ range σ) (hb : b ∉ U) : ∃ (P : Set A) (Q : Set (S × ℝ)),
      IsOpen P ∧ IsOpen Q ∧ a ∈ P ∧ b ∈ Q ∧ ∀ x : U, (x : S × ℝ) ∈ Q → σ x ∉ P := by
    refine ⟨Subtype.val ⁻¹' (u '' (univ ×ˢ Icc (-1) 1))ᶜ, univ ×ˢ Ioo (-1) 1,
      (((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed.isOpen_compl).preimage
        continuous_subtype_val, isOpen_univ.prod isOpen_Ioo, ?_, ?_, fun x hx h => h
          ⟨k x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩, rfl⟩⟩
    · rintro ⟨⟨p, t⟩, -, hp⟩
      have ht : t ≠ 0 := by
        rintro rfl
        exact a.2 ⟨p, hp⟩
      refine ha ⟨⟨(if t < 0 then p else f p, t), ht⟩, Subtype.ext ?_⟩
      rw [← hp]
      refine congrArg u (Prod.ext ?_ rfl)
      by_cases h0 : t < 0 <;> simp [k, h0]
    · have hb0 : b.2 = 0 := not_not.1 hb
      simp [hb0]
  obtain ⟨Z, _, _, _, _, ja, jb, hja, hjb, hla, hlb, hun, hab, hor⟩ :=
    GaugeAnalysis.Closure.exists_euclideanGluing (n := 3) (by simp) (by simp) U σ hinj hσ hsep
  obtain ⟨oZ, hoa, hob⟩ := hor (oY.restrictOpens A) (oS.prod Manifold3.realLine) fun x => by
    refine .of_comp_left (g := (Subtype.val : A → Y)) (oY.restrictOpens_preserves A (σ x)) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hσ x).contMDiffAt.mdifferentiableAt (by simp))
    exact .comp (g := u) (ho _) (.comp (g := k) (hk x x.2).2
      (Manifold.Orientation.restrictOpens_preserves _ U x)
      ((hk x x.2).1.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
      ((hs _).contMDiffAt.mdifferentiableAt (by simp))
      (((hk x x.2).1.contMDiffAt.mdifferentiableAt (by simp)).comp x
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
  have hba (b : S × ℝ) (hb : b ∈ U) : jb b = ja (σ ⟨b, hb⟩) := ((hab _ b).2 ⟨hb, rfl⟩).symm
  classical
  let F : Y → Z := fun y => if h : y ∈ A then ja ⟨y, h⟩ else jb (invFun u y)
  have hFA (a : A) : F a = ja a := dif_pos a.2
  have hF0 (p : S) : F (u (p, 0)) = jb (p, 0) :=
    (dif_neg (not_not.2 (mem_range_self p))).trans
      (congrArg jb (leftInverse_invFun hu.injective (p, 0)))
  have hne (a : A) (p : S) : ja a ≠ jb (p, 0) := fun h => ((hab _ _).1 h).1 rfl
  have hF : Bijective F := by
    refine ⟨fun y y' h => ?_, fun z => ?_⟩
    · by_cases hy : y ∈ A <;> by_cases hy' : y' ∈ A
      · exact congrArg Subtype.val
          (hja.injective ((hFA ⟨y, hy⟩).symm.trans (h.trans (hFA ⟨y', hy'⟩))))
      · obtain ⟨p, rfl⟩ := not_not.1 hy'
        exact (hne ⟨y, hy⟩ p ((hFA ⟨y, hy⟩).symm.trans (h.trans (hF0 p)))).elim
      · obtain ⟨p, rfl⟩ := not_not.1 hy
        exact (hne ⟨y', hy'⟩ p ((hFA ⟨y', hy'⟩).symm.trans (h.symm.trans (hF0 p)))).elim
      · obtain ⟨p, rfl⟩ := not_not.1 hy
        obtain ⟨p', rfl⟩ := not_not.1 hy'
        exact congrArg u (hjb.injective ((hF0 p).symm.trans (h.trans (hF0 p'))))
    · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ : z ∈ range ja ∪ range jb := hun ▸ mem_univ z
      · exact ⟨a, hFA a⟩
      · by_cases hb : b ∈ U
        · exact ⟨_, (hFA _).trans (hba b hb).symm⟩
        · obtain ⟨p, t⟩ := b
          obtain rfl : t = 0 := not_not.1 hb
          exact ⟨_, hF0 p⟩
  have hd (y : Y) (hy : y ∉ range fun p => u (p, 0)) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val A ⟨y, hy⟩) (hla ⟨y, hy⟩) (.of_forall hFA)
  have hr : IsReglued u jb f.toHomeomorph (Equiv.ofBijective F hF) :=
    { isOpenEmbedding_source := hu
      isOpenEmbedding_target := hjb
      apply_of_nonpos := fun p t ht => by
        rcases ht.eq_or_lt with rfl | ht
        · exact hF0 p
        · rw [hba (p, t) ht.ne, ← hFA]
          exact congrArg F (congrArg u (Prod.ext (if_pos ht).symm rfl))
      apply_of_pos := fun p t ht => by
        refine Eq.trans ?_ (hba (f p, t) ht.ne').symm
        rw [← hFA]
        exact congrArg F (congrArg u (Prod.ext
          ((f.symm_apply_apply p).symm.trans (if_neg (not_lt_of_gt ht)).symm) rfl))
      continuousAt := fun y hy => (hd y hy).contMDiffAt.continuousAt
      continuousAt_symm := fun z hz => by
        obtain ⟨y, rfl⟩ := hF.2 z
        have hy : y ∈ A := by
          rintro ⟨p, rfl⟩
          exact hz ⟨p, (hF0 p).symm⟩
        rw [hFA ⟨y, hy⟩, ← hja.continuousAt_iff]
        refine continuous_subtype_val.continuousAt.congr (.of_forall fun a => ?_)
        exact ((Equiv.symm_apply_eq _).2 (hFA a).symm).symm }
  exact ⟨Z, inferInstance, inferInstance, inferInstance, oZ, jb, .ofBijective F hF, inferInstance,
    hr.compactSpace, hr, hs, hlb, hd, fun y hy => .of_comp_right (j := (Subtype.val : A → Y))
      (w := ⟨y, hy⟩) (oY.restrictOpens_preserves A _)
      ((hoa ⟨y, hy⟩).congr_of_eventuallyEq (.of_forall fun a => (hFA a).symm))
      ((hd y hy).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)⟩

end FurtherProofs.InstantonKnot
