/-
The two models of manifolds with corners between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Links3.Proofs.Bordism.Translation
import Canon.Other.Proofs.TQFT.CornerBordism

/-!
# The two models of bordisms with corners

A published bordism between bordisms is charted over `[0, ∞) × ([0, ∞) × ℝᵐ)`, a bordism with
corners of the proofs over `(ℝᵐ × [0, ∞)) × [0, ∞)`.  Distributing the coordinates turns one model
into the other.  The collars of a face `F` are maps out of `[0, ∞) × F` in the first and out of
`F × [0, ∞)` in the second.

## Main definitions

* `Published3.Links.cornerHomeomorph m`: the change of model.
* `Published3.Links.OverCorner P`, `Published3.Links.OverTwo Q`: the same manifold over the other
  model.
* `Published3.Links.swapMap f`: the exchange of the factors of a collar, followed by a
  diffeomorphism of faces.
* `Published3.Links.SameBordism S W`: the bordisms `S` and `W` are the same manifold with the same
  collars.
-/

open scoped Manifold ContDiff Topology
open Set Function Module
open BordismB (ClosedOrientedManifold halfLine)
open Unoriented.BordismB (collarHomeomorph collarCoords)
open Published3.Links.OrientedBordism

noncomputable section

namespace Published3.Links

section Model

variable (m : ℕ)

/-- The model `[0, ∞) × ([0, ∞) × ℝᵐ)`, the second factor written as a half-space, as
`(ℝᵐ × [0, ∞)) × [0, ∞)`. -/
def cornerHomeomorph : ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1)) ≃ₜ
    ModelProd (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1) :=
  (Homeomorph.prodComm _ _).trans ((collarHomeomorph m).symm.prodCongr (Homeomorph.refl _))

/-- The change of model is smooth. -/
theorem contMDiffOn_cornerHomeomorph (n : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (Canon.cornerModel m) n
      (cornerHomeomorph m).toOpenPartialHomeomorph
      (cornerHomeomorph m).toOpenPartialHomeomorph.source := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (m + 1)) =>
      (((WithLp.toLp 2 fun j => p.2.ofLp (collarCoords m (Sum.inl j)) : EuclideanSpace ℝ (Fin m)),
        (WithLp.toLp 2 fun j => p.2.ofLp (collarCoords m (Sum.inr j)) :
          EuclideanSpace ℝ (Fin 1))), p.1))
    (cornerHomeomorph m).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk (ContDiff.prodMk ?_ ?_) contDiff_fst)
  · exact contDiff_piLp' 2 fun j =>
      (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := collarCoords m (Sum.inl j))).comp contDiff_snd
  · exact contDiff_piLp' 2 fun j =>
      (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := collarCoords m (Sum.inr j))).comp contDiff_snd

/-- The inverse change of model is smooth. -/
theorem contMDiffOn_cornerHomeomorph_symm (n : WithTop ℕ∞) :
    ContMDiffOn (Canon.cornerModel m) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) n
      (cornerHomeomorph m).toOpenPartialHomeomorph.symm
      (cornerHomeomorph m).toOpenPartialHomeomorph.target := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) =>
      (p.2, (WithLp.toLp 2 fun i => Sum.elim p.1.1.ofLp p.1.2.ofLp ((collarCoords m).symm i) :
        EuclideanSpace ℝ (Fin (m + 1)))))
    (cornerHomeomorph m).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk contDiff_snd (contDiff_piLp' 2 fun i => ?_))
  obtain ⟨s, rfl⟩ := (collarCoords m).surjective i
  cases s with
  | inl j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp (contDiff_fst.comp contDiff_fst)
  | inr j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp (contDiff_snd.comp contDiff_fst)

variable {m}

section Two

variable (P : Type) [TopologicalSpace P]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) P]

/-- The change of model is defined everywhere. -/
theorem chartAt_mem_cornerHomeomorph_source (x : P) :
    chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) x x ∈
      (cornerHomeomorph m).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A manifold with corners over the published model, charted over that of the proofs. -/
abbrev OverCorner : Type :=
  Manifold.ModelChange (cornerHomeomorph m).toOpenPartialHomeomorph P
    (chartAt_mem_cornerHomeomorph_source (m := m) P)

instance OverCorner.instIsManifold [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ P] :
    IsManifold (Canon.cornerModel m) ∞ (OverCorner (m := m) P) :=
  Manifold.ModelChange.isManifold _ _ (contMDiffOn_cornerHomeomorph m ∞)
    (contMDiffOn_cornerHomeomorph_symm m ∞) P _

/-- The identity onto the manifold over the model of the proofs. -/
def OverCorner.diffeomorph [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ P] :
    P ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), Canon.cornerModel m⟯ OverCorner (m := m) P :=
  Manifold.ModelChange.diffeomorph _ _ (contMDiffOn_cornerHomeomorph m ∞)
    (contMDiffOn_cornerHomeomorph_symm m ∞) P _

end Two

section Corner

variable (Q : Type) [TopologicalSpace Q] [ChartedSpace (ModelProd (ModelProd
  (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) Q]

/-- The inverse change of model is defined everywhere. -/
theorem chartAt_mem_cornerHomeomorph_target (x : Q) :
    chartAt (ModelProd (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1)) x x ∈ (cornerHomeomorph m).toOpenPartialHomeomorph.symm.source :=
  mem_univ _

/-- A manifold with corners over the model of the proofs, charted over the published one. -/
abbrev OverTwo : Type :=
  Manifold.ModelChange (cornerHomeomorph m).toOpenPartialHomeomorph.symm Q
    (chartAt_mem_cornerHomeomorph_target (m := m) Q)

instance OverTwo.instIsManifold [IsManifold (Canon.cornerModel m) ∞ Q] :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (OverTwo (m := m) Q) :=
  Manifold.ModelChange.isManifold (Canon.cornerModel m) _ (contMDiffOn_cornerHomeomorph_symm m ∞)
    (contMDiffOn_cornerHomeomorph m ∞) Q _

/-- The identity onto the manifold over the published model. -/
def OverTwo.diffeomorph [IsManifold (Canon.cornerModel m) ∞ Q] :
    Q ≃ₘ^∞⟮Canon.cornerModel m, (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ OverTwo (m := m) Q :=
  Manifold.ModelChange.diffeomorph (Canon.cornerModel m) _ (contMDiffOn_cornerHomeomorph_symm m ∞)
    (contMDiffOn_cornerHomeomorph m ∞) Q _

end Corner

end Model

section Transport

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type*} [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} {C : Type*} [TopologicalSpace C] [ChartedSpace HC C]
  {ED : Type*} [NormedAddCommGroup ED] [NormedSpace ℝ ED] {HD : Type*} [TopologicalSpace HD]
  {ID : ModelWithCorners ℝ ED HD} {D : Type*} [TopologicalSpace D] [ChartedSpace HD D]
  {e : A ≃ₘ^∞⟮IA, IB⟯ B} {k : C ≃ₘ^∞⟮IC, ID⟯ D} {c : B → C}

/-- An injective map stays injective between diffeomorphic manifolds. -/
theorem injective_transport (hc : Injective c) : Injective (k ∘ c ∘ e) :=
  k.toEquiv.injective.comp (hc.comp e.toEquiv.injective)

/-- Disjoint ranges stay disjoint between diffeomorphic manifolds. -/
theorem disjoint_transport {EA' : Type*} [NormedAddCommGroup EA'] [NormedSpace ℝ EA']
    {HA' : Type*} [TopologicalSpace HA'] {IA' : ModelWithCorners ℝ EA' HA'} {A' : Type*}
    [TopologicalSpace A'] [ChartedSpace HA' A'] {B' : Type*} [TopologicalSpace B']
    [ChartedSpace HB B'] {e' : A' ≃ₘ^∞⟮IA', IB⟯ B'} {c' : B' → C}
    (h : Disjoint (range c) (range c')) :
    Disjoint (range (k ∘ c ∘ e)) (range (k ∘ c' ∘ e')) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, rfl⟩ ⟨a', ha'⟩
  exact disjoint_left.1 h ⟨e a, rfl⟩ ⟨e' a', k.toEquiv.injective ha'⟩

/-- A local diffeomorphism stays one between diffeomorphic manifolds. -/
theorem isLocalDiffeomorph_transport (hc : IsLocalDiffeomorph IB IC ∞ c) :
    IsLocalDiffeomorph IA ID ∞ (k ∘ c ∘ e) := fun p =>
  ((e.isLocalDiffeomorph p).comp _ _ (hc _)).comp _ _ (k.isLocalDiffeomorph _)

variable [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IC 1 C] [IsManifold ID 1 D]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oC : Manifold.Orientation IC C} {oD : Manifold.Orientation ID D}

/-- A local diffeomorphism which preserves orientation does so after two reversals. -/
theorem preserves_transport (he : oA.Reverses oB e) (hk : oC.Reverses oD k)
    (hc : IsLocalDiffeomorph IB IC ∞ c) (ho : oB.Preserves oC c) :
    oA.Preserves oD (k ∘ c ∘ e) := fun p =>
  (Manifold.Orientation.neg_preserves_iff.2 hk _).comp
    ((Manifold.Orientation.preserves_neg_neg_iff.2 ho _).comp (he p)
      ((hc _).mdifferentiableAt (by simp)) (e.mdifferentiable (by simp) p))
    (k.mdifferentiable (by simp) _)
    (((hc _).mdifferentiableAt (by simp)).comp p (e.mdifferentiable (by simp) p))

/-- A local diffeomorphism which reverses orientation does so after two reversals. -/
theorem reverses_transport (he : oA.Reverses oB e) (hk : oC.Reverses oD k)
    (hc : IsLocalDiffeomorph IB IC ∞ c) (ho : oB.Reverses oC c) :
    oA.Reverses oD (k ∘ c ∘ e) :=
  preserves_transport (oC := -oC) (oD := -oD) he (Manifold.Orientation.preserves_neg_neg_iff.2 hk)
    hc ho

end Transport

section Swap

variable {m : ℕ} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace (m + 1)) F]

/-- The exchange of the factors of a collar, followed by a diffeomorphism of faces. -/
def swapMap (f : G ≃ₘ^∞⟮IG, 𝓡∂ (m + 1)⟯ F) : (G × EuclideanHalfSpace 1)
    ≃ₘ^∞⟮IG.prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × F) :=
  (Diffeomorph.prodComm IG (𝓡∂ 1) G (EuclideanHalfSpace 1) ∞).trans
    (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞) f)

/-- The signs of two dimensions which follow each other are opposite. -/
theorem twist_succ_twist [IsManifold IG 1 G] (o : Manifold.Orientation IG G) :
    twist (m + 1) (twist m o) = -o := by
  unfold twist
  by_cases hm : Even m
  · rw [if_neg (Nat.even_add_one.not.2 (not_not.2 hm)), if_pos hm]
  · rw [if_pos (Nat.even_add_one.2 hm), if_neg hm]

/-- If `f` preserves orientation up to the sign `(-1) ^ m`, where `m + 1` is the dimension of the
faces, the exchange reverses the product orientations. -/
theorem reverses_swapMap [IsManifold IG 1 G] [IsManifold (𝓡∂ (m + 1)) 1 F]
    [FiniteDimensional ℝ EG] {f : G ≃ₘ^∞⟮IG, 𝓡∂ (m + 1)⟯ F} {oG : Manifold.Orientation IG G}
    {oF : Manifold.Orientation (𝓡∂ (m + 1)) F} (hG : finrank ℝ EG = m + 1)
    (hf : oG.Preserves (twist m oF) f) :
    (oG.prod halfLine).Reverses (halfLine.prod oF) (swapMap f) := by
  have h₁ := preserves_swap_twist (m + 1) oG halfLine (by simp [hG])
  have h₂ : (halfLine.prod oG).Preserves (halfLine.prod (twist m oF))
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞) f) :=
    (Manifold.Orientation.preserves_diffeomorph_refl _).prodMap hf mdifferentiable_id
      (f.mdifferentiable (by simp))
  have h₃ : halfLine.prod (twist m oF) = twist m (halfLine.prod oF) := by
    unfold twist
    split_ifs
    · rfl
    · exact halfLine.prod_neg oF
  rw [h₃, ← preserves_twist_twist_iff (m + 1), twist_succ_twist] at h₂
  exact Manifold.Orientation.Preserves.diffeomorph_trans
    (f := Diffeomorph.prodComm IG (𝓡∂ 1) G (EuclideanHalfSpace 1) ∞) h₁ h₂

end Swap

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The published bordism `S` and the bordism `W` of the proofs are the same manifold with the same
collars: an identification of their points which respects the collars, and the orientations up to
the sign `(-1) ^ m` of the exchange of the collar factors. -/
structure SameBordism (S : BordismB M N) (W : Canon.Bordism M.toOther N.toOther) where
  /-- The identification of the points. -/
  diffeo : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ W.carrier
  preserves : (twist m S.orientation).Preserves (Manifold.Orientation.ofOther W.orientation) diffeo
  inCollar : ∀ (t : EuclideanHalfSpace 1) (x : M.carrier),
    diffeo (S.inCollar (t, x)) = W.inCollar (x, t)
  outCollar : ∀ (t : EuclideanHalfSpace 1) (y : N.carrier),
    diffeo (S.outCollar (t, y)) = W.outCollar (y, t)

/-- A published bordism, read as a bordism of the proofs, is the same. -/
def sameToBordism (S : BordismB M N) : SameBordism S (ofOfficial S) where
  diffeo := ofOfficialDiffeomorph S
  preserves := preserves_ofOfficialDiffeomorph S
  inCollar _ _ := rfl
  outCollar _ _ := rfl

/-- A bordism of the proofs, read as a published bordism, is the same. -/
def sameOfBordism (W : Canon.Bordism M.toOther N.toOther) : SameBordism (official W) W where
  diffeo := (officialDiffeomorph W).symm
  preserves := by
    have h := (preserves_officialDiffeomorph W).diffeomorph_symm
    rw [← preserves_twist_twist_iff m, twist_twist] at h
    exact h
  inCollar _ _ := rfl
  outCollar _ _ := rfl

namespace SameBordism

variable {S : BordismB M N} {W : Canon.Bordism M.toOther N.toOther} (h : SameBordism S W)

/-- The collar of a face, with the half line last, onto the collar with the half line first. -/
def face : W.Collar ≃ₘ^∞⟮Canon.cornerModel m, (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
    (EuclideanHalfSpace 1 × S.carrier) :=
  swapMap h.diffeo.symm

/-- The exchange of the factors of the collar of a face reverses the orientations. -/
theorem reverses_face : ((Manifold.Orientation.ofOther W.orientation).prod halfLine).Reverses
    (halfLine.prod S.orientation) h.face :=
  reverses_swapMap (by simp) h.preserves.diffeomorph_symm

end SameBordism

/-- The cylinder `M × [0, 1]` of the proofs onto the published cylinder; near the ends it respects
the collars. -/
def cylinderCopy (M : ClosedOrientedManifold m) :
    (M.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯
      (BordismB.cylinder M).carrier :=
  ((Diffeomorph.refl (𝓡 m) M.carrier ∞).prodCongr BordismB.intervalReparam.symm).trans
    ((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (Icc (0 : ℝ) 1) ∞).trans
      (BordismB.cylinderDiffeomorph M).symm)

/-- It preserves the orientations up to the sign of the exchange of the factors. -/
theorem preserves_cylinderCopy (M : ClosedOrientedManifold m) :
    (M.orientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (twist m (BordismB.cylinder M).orientation) (cylinderCopy M) := by
  have hk : (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1)
      BordismB.intervalReparam := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_icc]
    exact BordismB.exists_intervalReparam.choose_spec.1
  have h₁ : (M.orientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (M.orientation.prod (Manifold.Orientation.icc 0 1))
      ((Diffeomorph.refl (𝓡 m) M.carrier ∞).prodCongr BordismB.intervalReparam.symm) :=
    (Manifold.Orientation.preserves_diffeomorph_refl _).prodMap hk.diffeomorph_symm
      mdifferentiable_id (BordismB.intervalReparam.symm.mdifferentiable (by simp))
  refine h₁.diffeomorph_trans (Manifold.Orientation.Preserves.diffeomorph_trans
    (f := Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (Icc (0 : ℝ) 1) ∞)
    (preserves_swap_twist m M.orientation (Manifold.Orientation.icc 0 1) (by simp))
    ((preserves_twist_twist_iff m).2 (BordismB.preserves_cylinderDiffeomorph_symm M)))

/-- The collar of a side, with the half line last, onto the collar with the half line first. -/
def side (M : ClosedOrientedManifold m) : M.toOther.SideCollar
    ≃ₘ^∞⟮Canon.cornerModel m, (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
      (EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :=
  swapMap (cylinderCopy M)

/-- The exchange of the factors of the collar of a side reverses the orientations. -/
theorem reverses_side (M : ClosedOrientedManifold m) :
    ((M.orientation.prod (Manifold.Orientation.icc 0 1)).prod halfLine).Reverses
      (halfLine.prod (BordismB.cylinder M).orientation) (side M) :=
  reverses_swapMap (by simp) (preserves_cylinderCopy M)

end Published3.Links
