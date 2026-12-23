import Canon.Lemmas.FurtherNotions.FilledBordism.ArrowFillings
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.HalfExtension
import Canon.Lemmas.FurtherNotions.FilledBordism.CornerManifold
import Canon.Lemmas.FurtherNotions.FilledBordism.FaceOfWhole
import Canon.Lemmas.FurtherNotions.FilledBordism.WholeBordism

/-!
# The boundary of the bounding 4-manifold of a filled cobordism

The 4-manifold `W` of a filled cobordism `M` between the fillings `H₀` and `H₁` has the boundary
`H₀ ∪ M ∪ −H₁`.

## Main result

* `FurtherNotions.FilledCobordism.exists_boundary_eq`: the statement.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- A cell with a nonempty 4-manifold between two heights has different heights. -/
theorem IsWhole.height_lt {K : Fin 1 → SimplexCategory}
    {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 K))) _⦋0⦌} {s t : ℝ} {r : ℕ} {W : Bordism.CornerPiece}
    {j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) c = p) (h : IsWhole (positiveFrames hφ c s t) W j) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (w : W.carrier) : height p 0 s < height p (Fin.last _) t := by
  obtain ⟨r₀, hr₀⟩ := exists_strSimplex p
  obtain ⟨σ, hσI, -, hG⟩ := hr₀ (max r r₀) (by omega)
  have hj := h.comp_diffeomorph (r' := max r r₀) (by omega) (Diffeomorph.refl _ _ _) (.id _)
  have hr (w) := (hj.range_eq hp hG).le ⟨w, rfl⟩
  obtain ⟨-, hd, -, -⟩ := hj.2.2.2.2 w
  refine lt_of_le_of_ne ((hr w).2.2.1.trans (hr w).2.2.2) fun heq => ?_
  refine mfderiv_comp_ne_zero hd σ.isSubmanifold_base (hj.2.1.mdifferentiableAt (by simp))
    (.of_forall fun w => (hr w).1) (hj.injective_mfderiv w) (L := heightCoord _ 3) ?_ ?_
  · obtain ⟨v, hv, hv1⟩ := exists_heightCoord_eq_one (i := 3) (hr w).1 0
      (by rw [hσI]; exact (le_height hs 0).trans (hr w).2.2.1)
      (by rw [hσI]; exact ((hr w).2.2.2.trans_eq heq.symm).trans (height_le hs' 0))
    exact ⟨v, hv, by rw [hv1]; exact one_ne_zero⟩
  · have h1 : (fun w => heightCoord (max r r₀) 3 ((pad r (max r r₀) ∘ j ∘ Diffeomorph.refl
        W.modelWithCorners W.carrier ∞) w)) = fun _ => height p 0 s :=
      funext fun w => le_antisymm ((hr w).2.2.2.trans_eq heq.symm) (hr w).2.2.1
    rw [h1, mfderiv_const]
    rfl

variable {N₀ N₁ : FilledSurface hφ} {f : N₀ ⟶ N₁}

/-- **The boundary of the bounding 4-manifold of a filled cobordism** consists of the first filling,
the bordism and the second filling.  With the outward normal first the second filling has the
opposite orientation.  The ends of the bordism are the boundaries of the fillings. -/
theorem FilledCobordism.exists_boundary_eq (F : FilledCobordism f) :
    ∃ (i₀ : N₀.filling.carrier → F.bounding.carrier) (i : F.bordism.carrier → F.bounding.carrier)
      (i₁ : N₁.filling.carrier → F.bounding.carrier),
      (ContMDiff (𝓡∂ 3) F.bounding.modelWithCorners ∞ i₀ ∧ Function.Injective i₀ ∧
        ∀ x, Bordism.InducesAt N₀.filling.orientation i₀ F.bounding.orientation x) ∧
      (ContMDiff (𝓡∂ 3) F.bounding.modelWithCorners ∞ i ∧ Function.Injective i ∧
        ∀ x, Bordism.InducesAt F.bordism.orientation i F.bounding.orientation x) ∧
      (ContMDiff (𝓡∂ 3) F.bounding.modelWithCorners ∞ i₁ ∧ Function.Injective i₁ ∧
        ∀ x, Bordism.InducesAt (-N₁.filling.orientation) i₁ F.bounding.orientation x) ∧
      F.bounding.modelWithCorners.boundary F.bounding.carrier = range i₀ ∪ range i ∪ range i₁ ∧
      (∀ x, i (F.bordism.inEnd x) = i₀ (N₀.filling.outEnd x)) ∧
      ∀ x, i (F.bordism.outEnd x) = i₁ (N₁.filling.outEnd x) := by
  obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) F.cell = p := ⟨_, rfl⟩
  have h₀ := N₀.isFace_end hp 0 F.source
  have h₁ := N₁.isFace_end hp 1 F.target
  obtain ⟨i₀, hi₀, hj₀⟩ := h₀.exists_map_of_isWhole F.isWhole
  obtain ⟨i₁, hi₁, hj₁⟩ := h₁.exists_map_of_isWhole F.isWhole
  obtain ⟨i, hi, hj⟩ := F.isFace.exists_map_of_isWhole F.isWhole
  have hinj {N : Type} {r : ℕ} {u : N → (Fin r → ℝ) × (Fin 4 → ℝ)} {k : N → F.bounding.carrier}
      (hu : Function.Injective u) (hk : ∀ x, extend (F.boundingEmbedding (k x)) = extend (u x)) :
      Function.Injective k := fun x y hxy => hu (extend_injective
    ((hk x).symm.trans ((congrArg (fun w => extend (F.boundingEmbedding w)) hxy).trans (hk y))))
  have hbox : ∀ y ∈ Prod.fst '' positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      F.cell (1 / 2) (1 / 2), 0 ≤ y.1 0 ∧ y.2 3 ∈
        Icc (height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p 0 (1 / 2))
          (height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p (Fin.last _) (1 / 2)) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw3, q, hq⟩ := (mem_positiveFrames_iff hp).1 hw
    obtain ⟨r, hr⟩ := exists_strSimplex p
    obtain ⟨σ, -, -, hG⟩ := hr r le_rfl
    exact ⟨(hG.le (hq 0)).2, hw3⟩
  refine ⟨i₀, i, i₁, ⟨hi₀, hinj h₀.2.1 hj₀, fun x => ?_⟩, ⟨hi, hinj F.isFace.2.1 hj, fun x => ?_⟩,
    ⟨hi₁, hinj h₁.2.1 hj₁, fun x => ?_⟩, ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨ν, hν, h, -⟩ := h₀.exists_inducesAt F.isWhole hi₀ hj₀
      (f := (LinearMap.proj 3).comp (LinearMap.snd ℝ _ _)) (fun y hy => hy.1)
        (fun y hy => (hbox y hy).2.1) x
    exact h hν
  · obtain ⟨ν, hν, h, -⟩ := F.isFace.exists_inducesAt F.isWhole hi hj
      (f := (LinearMap.proj 0).comp (LinearMap.fst ℝ _ _)) (fun y hy => hy.1)
        (fun y hy => (hbox y hy).1) x
    exact h hν
  · obtain ⟨ν, hν, -, h⟩ := h₁.exists_inducesAt F.isWhole hi₁ hj₁
      (f := -(LinearMap.proj 3).comp (LinearMap.snd ℝ _ _)) (fun y hy => congrArg Neg.neg hy.1)
        (fun y hy => neg_le_neg (hbox y hy).2.2) x
    exact h (neg_pos.2 hν)
  · obtain _ | ⟨⟨w₀⟩⟩ := isEmpty_or_nonempty F.bounding.carrier
    · exact (Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm
    obtain ⟨W₀, _, _, _, _, _, _, o, r, j₀, h, hb⟩ := exists_cornerManifold hφ hp
      (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
        (F.isWhole.height_lt hp (by norm_num) (by norm_num) w₀)
    obtain ⟨d, -, hd⟩ := h.exists_diffeomorph F.isWhole
    rw [← d.image_boundary (by simp), h₀.range_map_eq F.isWhole hj₀, h₁.range_map_eq F.isWhole hj₁,
      F.isFace.range_map_eq F.isWhole hj]
    refine Set.ext fun w => ?_
    obtain ⟨w, rfl⟩ := d.surjective w
    refine d.injective.mem_set_image.trans ((Set.ext_iff.1 hb w).trans ?_)
    have hw : extend (F.boundingEmbedding (d.toEquiv w)) = extend (j₀ w) := hd w
    simp only [mem_union, mem_ofPred_eq, hw]
    exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩
  · exact F.isWhole.2.2.1 (extend_injective ((hj _).trans ((F.embedding_inEnd x).trans
      (hj₀ _).symm)))
  · exact F.isWhole.2.2.1 (extend_injective ((hj _).trans ((F.embedding_outEnd x).trans
      (hj₁ _).symm)))

end FurtherNotions
