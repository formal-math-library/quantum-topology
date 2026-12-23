/-
The manifold glued from two manifolds along collars of ends exists, and it is oriented when the
gluing diffeomorphism reverses the orientation.
-/
import Canon.Lemmas.Links2.Collar.Gluing
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Topology.GluedSpaceOpen
import Canon.Skein.CollarAction

/-!
# The manifold glued along collars of ends

Let `a : F × ℝ → A` and `b : G × ℝ → B` be end collars, and let `φ` be a diffeomorphism of `F` onto
`G`.  The quotient of the disjoint union of `A` and `B` that identifies `a (p, t)` with
`b (φ p, -t)` is a manifold glued from `A` and `B` by `φ`.  If the pieces are oriented, their
collars preserve the orientation and `φ` reverses it, the glued manifold has exactly one orientation
which agrees with those of the pieces.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Collar

variable {E H E₁ H₁ E₂ H₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I : ModelWithCorners ℝ E H} {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J₁ ∞ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₂ G] [IsManifold J₂ ∞ G]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {a : F × ℝ → A} {b : G × ℝ → B}

omit [IsManifold J₁ ∞ F] in
/-- The identification of the first collar with the second one is smooth. -/
private theorem contMDiff_across (hb : IsEndCollar J₂ I b) (φ : F ≃ₘ^∞⟮J₁, J₂⟯ G) :
    ContMDiff (J₁.prod 𝓘(ℝ, ℝ)) I ∞ fun q : F × ℝ => b (φ q.1, -q.2) :=
  hb.isLocalDiffeomorph.contMDiff.comp
    ((φ.contMDiff.comp contMDiff_fst).prodMk (contDiff_neg.contMDiff.comp contMDiff_snd))

/-- Near a point of the first collar, a smooth map of the first piece to the second one restricts to
the identification of the two collars. -/
private theorem exists_transition (ha : IsEndCollar J₁ I a) (hb : IsEndCollar J₂ I b)
    (φ : F ≃ₘ^∞⟮J₁, J₂⟯ G) (p : F) (t : ℝ) :
    ∃ τ : A → B, ContMDiffAt I I ∞ τ (a (p, t)) ∧
      (∀ᶠ z in 𝓝 (a (p, t)), ∃ q s, a (q, s) = z ∧ b (φ q, -s) = τ z) ∧
        ∀ᶠ q in 𝓝 (p, t), τ (a q) = b (φ q.1, -q.2) := by
  have h := ha.isLocalDiffeomorph (p, t)
  refine ⟨fun z => b (φ (h.localInverse z).1, -(h.localInverse z).2),
    (contMDiff_across hb φ _).comp _ h.localInverse_contMDiffAt, ?_, ?_⟩
  · filter_upwards [h.localInverse_eventuallyEq_right] with z hz
    exact ⟨_, _, hz, rfl⟩
  · filter_upwards [h.localInverse_eventuallyEq_left] with q hq
    rw [show h.localInverse (a q) = q from hq]

/-- **The glued manifold exists.**  The pieces are glued along their end collars by any
diffeomorphism of the two boundary pieces. -/
theorem exists_isGluing (ha : IsEndCollar J₁ I a) (hb : IsEndCollar J₂ I b)
    (φ : F ≃ₘ^∞⟮J₁, J₂⟯ G) :
    ∃ (_ : ChartedSpace H (GluedSpace a fun p : F × ℝ => b (φ p.1, -p.2)))
      (_ : IsManifold I ∞ (GluedSpace a fun p : F × ℝ => b (φ p.1, -p.2))),
      IsGluing I a b φ (GluedSpace.inl a fun p : F × ℝ => b (φ p.1, -p.2))
        (GluedSpace.inr a fun p : F × ℝ => b (φ p.1, -p.2)) := by
  set β : F × ℝ → B := fun p => b (φ p.1, -p.2) with hβ
  have hβi : Injective β := fun p q h => by
    have h1 := hb.injective h
    exact Prod.ext (φ.injective (congrArg Prod.fst h1)) (neg_injective (congrArg Prod.snd h1))
  have hβe : IsOpenEmbedding β := hb.isOpenEmbedding.comp
    ((φ.toHomeomorph.prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding)
  have hl := GluedSpace.isOpenEmbedding_inl_of_isOpen ha.isOpenEmbedding hβe
  have hr := GluedSpace.isOpenEmbedding_inr_of_isOpen ha.isOpenEmbedding hβe
  have hiff : ∀ (x : A) (y : B), GluedSpace.inl a β x = GluedSpace.inr a β y ↔
      ∃ p t, a (p, t) = x ∧ b (φ p, -t) = y := fun x y => by
    rw [GluedSpace.inl_eq_inr_iff ha.injective hβi]
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q.1, q.2, h1.symm, h2.symm⟩,
      fun ⟨p, t, h1, h2⟩ => ⟨(p, t), h1.symm, h2.symm⟩⟩
  have hq : IsLocalHomeomorph (Sum.elim (GluedSpace.inl a β) (GluedSpace.inr a β)) :=
    Manifold.isLocalHomeomorph_sumElim hl.isLocalHomeomorph hr.isLocalHomeomorph
  have hs : Surjective (Sum.elim (GluedSpace.inl a β) (GluedSpace.inr a β)) := fun z =>
    (GluedSpace.exists_inl_or_inr z).elim (fun ⟨x, hx⟩ => ⟨Sum.inl x, hx.symm⟩)
      fun ⟨y, hy⟩ => ⟨Sum.inr y, hy.symm⟩
  have ht : Manifold.HasContMDiffTransitions I ∞
      (Sum.elim (GluedSpace.inl a β) (GluedSpace.inr a β)) := by
    refine Manifold.hasContMDiffTransitions_sumElim
      (Manifold.hasContMDiffTransitions_of_injective hl.injective)
      (Manifold.hasContMDiffTransitions_of_injective hr.injective) ?_ ?_
    · intro x y hxy
      obtain ⟨p, t, rfl, rfl⟩ := (hiff x y).1 hxy
      obtain ⟨τ, h1, h2, h3⟩ := exists_transition ha hb φ p t
      refine ⟨τ, h1, h3.self_of_nhds, ?_⟩
      filter_upwards [h2] with z ⟨q, s, hz, hz'⟩
      exact ((hiff _ _).2 ⟨q, s, hz, hz'⟩).symm
    · intro y x hxy
      obtain ⟨p, t, rfl, rfl⟩ := (hiff x y).1 hxy.symm
      obtain ⟨τ, h1, h2, h3⟩ := exists_transition hb ha φ.symm (φ p) (-t)
      refine ⟨τ, h1, ?_, ?_⟩
      · have h4 := h3.self_of_nhds
        rwa [φ.symm_apply_apply, neg_neg] at h4
      · filter_upwards [h2] with z ⟨q, s, hz, hz'⟩
        exact (hiff _ _).2 ⟨φ.symm q, -s, hz', by rw [φ.apply_symm_apply, neg_neg, hz]⟩
  let cs : ChartedSpace H (GluedSpace a β) := hq.chartedSpace hs
  have hm : IsManifold I ∞ (GluedSpace a β) := Manifold.isManifold_chartedSpace hq hs ht
  have hd : IsLocalDiffeomorph I I ∞ (Sum.elim (GluedSpace.inl a β) (GluedSpace.inr a β)) :=
    Manifold.isLocalDiffeomorph_chartedSpace hq hs ht
  exact ⟨cs, hm, ha, hb,
    fun x => (isLocalDiffeomorphAt_comp_inl_iff (f := Sum.elim _ _)).2 (hd (Sum.inl x)),
    fun y => (isLocalDiffeomorphAt_comp_inr_iff (f := Sum.elim _ _)).2 (hd (Sum.inr y)),
    hl.injective, hr.injective,
    by
      rw [eq_univ_iff_forall]
      intro z
      exact (GluedSpace.exists_inl_or_inr z).imp (fun ⟨x, hx⟩ => ⟨x, hx.symm⟩)
        fun ⟨y, hy⟩ => ⟨y, hy.symm⟩,
    hiff⟩

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  {oF : Manifold.Orientation J₁ F} {oG : Manifold.Orientation J₂ G} {oA : Manifold.Orientation I A}
  {oB : Manifold.Orientation I B} {φ : F ≃ₘ^∞⟮J₁, J₂⟯ G}

omit [FiniteDimensional ℝ E₂] in
/-- The collars of ends that preserve orientation are the oriented end collars. -/
theorem isCollarOfEnd_iff :
    Skein.IsCollarOfEnd oF oA a ↔
      IsEndCollar J₁ I a ∧ (Skein.thickenedOrientation oF).Preserves oA a :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.2.2.1⟩, fun h => ⟨h.1.1, h.1.2, h.2, h.1.3⟩⟩

/-- The identification of two oriented collars preserves orientation when the diffeomorphism of the
boundary pieces reverses it, because the heights are turned round. -/
private theorem preserves_across (hb : IsEndCollar J₂ I b)
    (hob : (Skein.thickenedOrientation oG).Preserves oB b) (hφ : oF.Reverses oG φ) :
    (Skein.thickenedOrientation oF).Preserves oB fun q : F × ℝ => b (φ q.1, -q.2) := by
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _
  have h2 := Manifold.Orientation.Preserves.prodMap hφ h1
    (φ.contMDiff.mdifferentiable (by simp)) differentiable_neg.mdifferentiable
  rw [Manifold.Orientation.neg_prod_neg] at h2
  exact fun q => (hob _).comp (h2 q) (hb.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
    ((φ.contMDiff.prodMap contDiff_neg.contMDiff).mdifferentiable (by simp) q)

/-- Near a point of the first collar, a smooth map of the first piece to the second one restricts to
the identification of the two collars, and it preserves the orientation there. -/
private theorem exists_oriented_transition (ha : IsEndCollar J₁ I a) (hb : IsEndCollar J₂ I b)
    (hoa : (Skein.thickenedOrientation oF).Preserves oA a)
    (hob : (Skein.thickenedOrientation oG).Preserves oB b) (hφ : oF.Reverses oG φ) (p : F) (t : ℝ) :
    ∃ τ : A → B, τ (a (p, t)) = b (φ p, -t) ∧
      (∀ᶠ z in 𝓝 (a (p, t)), ∃ q s, a (q, s) = z ∧ b (φ q, -s) = τ z) ∧
        MDifferentiableAt I I τ (a (p, t)) ∧ oA.PreservesAt oB τ (a (p, t)) := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_transition ha hb φ p t
  have h4 : MDifferentiableAt I I τ (a (p, t)) := h1.mdifferentiableAt (by simp)
  refine ⟨τ, h3.self_of_nhds, h2, h4, (hoa (p, t)).of_comp_right ?_ h4
    (ha.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)⟩
  refine (preserves_across hb hob hφ (p, t)).congr_of_eventuallyEq ?_
  filter_upwards [h3] with q hq
  exact hq.symm

variable [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {i : A → M} {j : B → M}

/-- **The orientation of a glued manifold.**  If the collars preserve the orientations of the pieces
and the gluing diffeomorphism reverses the orientation of the boundary, the glued manifold has
exactly one orientation which agrees with those of the pieces. -/
theorem IsGluing.existsUnique_orientation (h : IsGluing I a b φ i j)
    (hoa : (Skein.thickenedOrientation oF).Preserves oA a)
    (hob : (Skein.thickenedOrientation oG).Preserves oB b) (hφ : oF.Reverses oG φ) :
    ∃! oM : Manifold.Orientation I M, IsOrientedGluing oA oB oM a b φ i j := by
  have hφ' : oG.Reverses oF φ.symm :=
    Manifold.Orientation.neg_preserves_iff.1 hφ.diffeomorph_symm
  have key : ∃! oM : Manifold.Orientation I M, (oA.sum oB).Preserves oM (Sum.elim i j) := by
    refine Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (by simp) _
      h.isLocalDiffeomorph_sumElim h.surjective_sumElim ?_
    rintro (x | y) (x' | y') hxy
    · obtain rfl : x = x' := h.injective_left hxy
      exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
        Manifold.Orientation.preservesAt_id _ _⟩
    · obtain ⟨p, t, rfl, rfl⟩ := (h.apply_eq_apply_iff x y').1 hxy
      obtain ⟨τ, h1, h2, h3, h4⟩ := exists_oriented_transition h.isEndCollar_left
        h.isEndCollar_right hoa hob hφ p t
      refine ⟨Sum.elim (Sum.inr ∘ τ) Sum.inr, congrArg Sum.inr h1, ?_, ?_, ?_⟩
      · rw [nhds_inl, eventually_map]
        filter_upwards [h2] with z ⟨q, s, hz, hz'⟩
        exact ((h.apply_eq_apply_iff _ _).2 ⟨q, s, hz, hz'⟩).symm
      · exact (Manifold.mdifferentiableAt_comp_inl _ _).1
          ((ContMDiff.inr.mdifferentiable one_ne_zero _).comp _ h3)
      · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
          ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ τ _).2 h4)
    · obtain ⟨q, t, rfl, rfl⟩ := (h.symm.apply_eq_apply_iff y x').1 hxy
      obtain ⟨τ, h1, h2, h3, h4⟩ := exists_oriented_transition h.isEndCollar_right
        h.isEndCollar_left hob hoa hφ' q t
      refine ⟨Sum.elim Sum.inl (Sum.inl ∘ τ), congrArg Sum.inl h1, ?_, ?_, ?_⟩
      · rw [nhds_inr, eventually_map]
        filter_upwards [h2] with z ⟨q, s, hz, hz'⟩
        exact ((h.symm.apply_eq_apply_iff _ _).2 ⟨q, s, hz, hz'⟩).symm
      · exact (Manifold.mdifferentiableAt_comp_inr _ _).1
          ((ContMDiff.inl.mdifferentiable one_ne_zero _).comp _ h3)
      · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
          ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ τ _).2 h4)
    · obtain rfl : y = y' := h.injective_right hxy
      exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
        Manifold.Orientation.preservesAt_id _ _⟩
  obtain ⟨oM, hM, huniq⟩ := key
  rw [Manifold.Orientation.preserves_sum_iff] at hM
  refine ⟨oM, ⟨h, hM.1, hM.2⟩, fun o ho => huniq o ?_⟩
  exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨ho.preserves_left, ho.preserves_right⟩

end Published2.Collar
