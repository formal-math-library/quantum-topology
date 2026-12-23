/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceComponents.FirstPairing
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SpinorTube
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubeUnique
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Components

/-!
# The tube of a surface with several components

The tubes of connected surfaces have products, which are tubes of surfaces with several components.
They take exterior products of classes to the exterior products of their images.

## Main results

* `FurtherNotions.SurfaceComponents.exists_surfaceTube`: **the tube of a surface.**
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle Topology
open scoped TensorProduct

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section homeomorph

variable {G X Y H A P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace A] [MulAction G A] [TopologicalSpace P] [MulAction G P]
  {α : CompactOperatorBundle G Y H A} {τ : CompactOperatorBundle G X H P}

/-- The push-forward along a homeomorphism is inverse to the pull-back. -/
theorem push_pullClass [T2Space Y] {f : Y → X} {F : A → P} (hF : IsBundleMap α τ f F)
    (hf : IsHomeomorph f) (hb : IsBundleMapAlong (MonoidHom.id G) α τ f F)
    (y : equivariantK0 τ.action) :
    hF.push hf.isOpenEmbedding (hb.pullClass hf.isProperMap continuous_id y) = y := by
  obtain ⟨E, hE, hFE⟩ := exists_inverse hF hf
  have ho := (hf.homeomorph f).symm.isHomeomorph.isOpenEmbedding
  have hy : hF.push hf.isOpenEmbedding (hE.push ho y) = y := by
    rw [hF.push_push]
    exact (IsBundleMap.push_congr _ _ τ.isBundleMap_id IsOpenEmbedding.id hFE y).trans (push_id _ y)
  have hi : IsBundleMapAlong (MonoidHom.id G) α α id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := hb.pullClass_push hf.isProperMap continuous_id hi isProperMap_id hF hf.isOpenEmbedding
    α.isBundleMap_id IsOpenEmbedding.id (fun _ => rfl) (fun x _ => ⟨x, rfl⟩) (hE.push ho y)
  rw [hy, push_id, pullClass_self] at h
  rw [h, hy]

/-- **The tube of a homeomorphism**, for the spinors of another tube: push-forwards are images along
it. -/
theorem SpinorTube.exists_homeomorph {Y' X' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [TopologicalSpace X'] [MulAction G X'] (C' : SpinorTube G Y' X') {f : EquivariantMap G Y X}
    (hf : IsHomeomorph f.1) :
    ∃ C : SpinorTube G Y X, (∀ y, (C.map.1 (y, 0)).1 = f.1 y) ∧
      ∀ {H A P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [Nontrivial H] [TopologicalSpace A] [MulAction G A] [TopologicalSpace P] [MulAction G P]
        [TopologicalSpace Q] [MulAction G Q] {M : H →ₗ[ℂ] H →ₗ[ℂ] H},
        (∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w') →
        (Submodule.span ℂ (Set.range fun q : H × H => M q.1 q.2)).topologicalClosure = ⊤ →
        ∀ {α : CompactOperatorBundle G Y H A} {τ : CompactOperatorBundle G X H P}
          {σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q} {c},
          σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c →
          ∀ {F : A → P} (hF : IsBundleMap α τ f.1 F) {x}, α.augmentation x = 0 →
            C.IsImage α τ x (hF.push hf.isOpenEmbedding x) := by
  let j : EquivariantMap G (Y × C'.Source) (X × C'.Source) :=
    f.prodMap ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  have hj : IsOpenEmbedding j.1 := hf.isOpenEmbedding.prodMap IsOpenEmbedding.id
  refine ⟨⟨C'.Source, _, C'.source, C'.Source, _, C'.source, j, hj⟩, fun _ => rfl,
    fun {H A P Q} _ _ _ _ _ _ _ _ _ _ {M} hM hd {α τ σ c} hc {F} hF {x} hx => ?_⟩
  have hpt : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  obtain ⟨A', _, _, α', ⟨μ⟩⟩ := exists_pairing_of_tensor α σ hM hd EquivariantMap.fst hpt
  obtain ⟨P', _, _, τ', ⟨ν⟩⟩ := exists_pairing_of_tensor τ σ hM hd EquivariantMap.fst hpt
  obtain ⟨x', hx'⟩ := (μ.existsUnique_isProduct hpt hx hc.augmentation_eq_zero).exists
  have hy : τ.augmentation (hF.push hf.isOpenEmbedding x) = 0 := hF.push_mem_twistedK _ hx
  obtain ⟨y', hy'⟩ := (ν.existsUnique_isProduct hpt hy hc.augmentation_eq_zero).exists
  obtain ⟨u, hu⟩ := ((α.prodPairing C'.Source).existsUnique_isProduct IsHomeomorph.id hx
    C'.source.augmentation_thomClass_eq_zero).exists
  have hF' : IsBundleMap (α.prodSpace C'.Source) (τ.prodSpace C'.Source) j.1
      fun q => (F q.1, q.2) :=
    { continuous_map := (hF.continuous_map.comp continuous_fst).prodMk continuous_snd
      proj_map := fun q => Prod.ext (hF.proj_map q.1) rfl
      map_act := fun q u => Prod.ext (hF.map_act q.1 u) rfl
      map_smul := fun g q => Prod.ext (hF.map_smul g q.1) rfl }
  have hp := hu.push (μ' := τ.prodPairing C'.Source) hF
    (trivialTwisting G C'.Source ℂ).isBundleMap_id hF' hf.isOpenEmbedding IsOpenEmbedding.id hj rfl
      rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [push_id] at hp
  exact ⟨Q, _, _, σ, c, A', _, _, α', μ, x', P', _, _, τ', ν, y', hc, hx', hy',
    (show IsTubeImage α τ hj _ _ x _ from ⟨_, hF', u, hu, hp⟩).mul hx' hy'⟩

end homeomorph

section surface

variable {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}

variable (G d) in
/-- The **tube of a surface** with several components: one over its flat connections, suspended by a
vector for each incoming circle. -/
abbrev SurfaceTube {p q : ℕ} (S : SurfaceType p q) : Type 1 :=
  SpinorTube (Fin q → G) (S.Connection G ×
    WithTrivialAction (Fin q → G) (Fin p → EuclideanSpace ℝ (Fin d))) (CirclePower G d q)

variable (G d) in
/-- Tubes of all connected surfaces. -/
abbrev ComponentTubes : Type 1 :=
  ∀ g a b : ℕ, SpinorTube (Fin (b + 1) → G) (SurfaceConnection G g a b ×
    WithTrivialAction (Fin (b + 1) → G) (Fin a → EuclideanSpace ℝ (Fin d)))
      (CirclePower G d (b + 1))

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- The tube of a surface **takes exterior products of classes to those of their images** along the
tubes of its components. -/
def IsProductTube (D : ComponentTubes G d) {p q : ℕ} {S : SurfaceType p q} (C : SurfaceTube G d S) :
    Prop :=
  ∀ {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] {M : K →ₗ[ℂ] K →ₗ[ℂ] K},
    (∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w') →
    (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤ →
    ∀ {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)
      (Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) ≃+ T.CirclesK k),
      (∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x))) →
      ∀ (v : Fin p → τ.TwistedKDegree d) (w : ∀ i, ⨂[ℤ]^(S.outgoing i + 1) (τ.TwistedKDegree d)),
        (∀ i, (D (S.genus i) (S.incoming i) (S.outgoing i)).IsImage
          (pulledTwisting (SurfaceConnection.inMap G _ _ _) T) (T.twisting (S.outgoing i + 1))
          (pulledClass (SurfaceConnection.inMap G _ _ _) T
            (Ψ _ (PiTensorProduct.tprod ℤ fun j => v (S.inCircle ⟨i, j⟩))).val) (Ψ _ (w i)).val) →
        C.IsImage (pulledTwisting (S.inMap G) T) (T.twisting q)
          (pulledClass (S.inMap G) T (Ψ p (PiTensorProduct.tprod ℤ v)).val)
          (Ψ q (S.join ℤ (τ.TwistedKDegree d) w)).val

/-- **One more component.** -/
theorem exists_isProductTube_succ (hG : ∀ k, HasThomProducts (Fin k → G)) {D : ComponentTubes G d}
    (hD : ∀ g a b y k, (((D g a b).map.1 (y, 0)).1 k).1 =
      (SurfaceConnection.outMap G g a b).1 y.1 k) {N p q : ℕ} {g a b : Fin (N + 1) → ℕ}
    (e : (Σ i, Fin (a i)) ≃ Fin p) (o : (Σ i, Fin (b i + 1)) ≃ Fin q)
    {C' : SurfaceTube G d (rest g a b)}
    (hC' : ∀ y k, ((C'.map.1 (y, 0)).1 k).1 = ((rest g a b).outMap G).1 y.1 k)
    (hI' : IsProductTube D C') :
    ∃ C : SurfaceTube G d (⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q),
      (∀ y k, ((C.map.1 (y, 0)).1 k).1 =
        ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).outMap G).1 y.1 k) ∧ IsProductTube D C := by
  have h := (D (g 0) (a 0) (b 0)).exists_along (firstHom o G)
  obtain ⟨C₁, h₁, hI₁⟩ := h
  have h := C'.exists_along (restHom o G)
  obtain ⟨C₂, h₂, hI₂⟩ := h
  have h := SpinorTube.exists_prod (hG q) C₁ C₂ (isHomeomorph_joinConnections e o G d)
    (isHomeomorph_joinTargets o G d)
  obtain ⟨C, hC, hI⟩ := h
  refine ⟨C, fun y k => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (isHomeomorph_joinConnections e o G d).surjective y
    rw [outMap_joinConnections]
    refine (congrArg (fun z : CirclePower G d q => (z k).1) ((hC y.1 y.2).trans
      (congrArg₂ (fun u v => (joinTargets o G d).1 (u, v)) (h₁ y.1) (h₂ y.2)))).trans ?_
    change (Sum.elim ((D (g 0) (a 0) (b 0)).map.1 (y.1.out, 0)).1 (C'.map.1 (y.2.out, 0)).1
      ((splitCircles (c := fun i => b i + 1) o).symm k)).1 = _
    rcases (splitCircles (c := fun i => b i + 1) o).symm k with k | k
    · exact hD _ _ _ y.1.out k
    · exact hC' y.2.out k
  · intro K P _ _ _ _ _ _ M hM hd τ T Ψ hΨ v w hw
    have h := exists_sourcePairing (g := g) e o hM hd T Ψ hΨ
    obtain ⟨μ, hμ⟩ := h
    have h := exists_targetPairing (b := b) o hM hd T Ψ hΨ
    obtain ⟨ν, hν⟩ := h
    have h := hI' hM hd T Ψ hΨ (fun j => v (splitCircles e (.inr j))) (fun i => w i.succ)
        fun i => by
      have hv : (fun j => v (splitCircles e (.inr (finSigmaFinEquiv ⟨i, j⟩)))) =
        fun j => v (e ⟨i.succ, j⟩) := funext fun j => congrArg v (splitCircles_inr e i j)
      exact (congrArg (fun x => (D (g i.succ) (a i.succ) (b i.succ)).IsImage
        (pulledTwisting (SurfaceConnection.inMap G _ _ _) T) (T.twisting (b i.succ + 1))
          (pulledClass (SurfaceConnection.inMap G _ _ _) T (Ψ _ (PiTensorProduct.tprod ℤ x)).val)
            (Ψ _ (w i.succ)).val) hv).mpr (hw i.succ)
    have hv : joinTensor (τ.TwistedKDegree d) (splitCircles e)
        (PiTensorProduct.tprod ℤ fun j => v (e ⟨0, j⟩))
          (PiTensorProduct.tprod ℤ fun j => v (splitCircles e (.inr j))) =
            PiTensorProduct.tprod ℤ v := by
      rw [joinTensor_tprod]
      refine congrArg _ (funext fun c => ?_)
      obtain ⟨c | c, rfl⟩ := (splitCircles e).surjective c <;> rw [Equiv.symm_apply_apply] <;> rfl
    exact (congrArg₂ (fun s t => C.IsImage (pulledTwisting (SurfaceType.inMap _ G) T) (T.twisting q)
      (pulledClass (SurfaceType.inMap _ G) T (Ψ p s).val) (Ψ q t).val) hv
        (join_eq_joinTensor e o _ w).symm).mp (hI μ ν (hI₁ (hw 0)) (hI₂ h) (hμ _ _) (hν _ _))

/-- **The tube of the empty surface.** -/
theorem exists_isProductTube_zero (D : ComponentTubes G d) {p q : ℕ} {g a b : Fin 0 → ℕ}
    (e : (Σ i, Fin (a i)) ≃ Fin p) (o : (Σ i, Fin (b i + 1)) ≃ Fin q) :
    ∃ C : SurfaceTube G d (⟨0, g, a, b, e, o⟩ : SurfaceType p q),
      (∀ y k, ((C.map.1 (y, 0)).1 k).1 =
        ((⟨0, g, a, b, e, o⟩ : SurfaceType p q).outMap G).1 y.1 k) ∧ IsProductTube D C := by
  obtain rfl : p = 0 := by simpa using (Fintype.card_congr e).symm
  obtain rfl : q = 0 := by simpa using (Fintype.card_congr o).symm
  let S : SurfaceType 0 0 := ⟨0, g, a, b, e, o⟩
  let f : EquivariantMap (Fin 0 → G) (S.Connection G ×
      WithTrivialAction (Fin 0 → G) (Fin 0 → EuclideanSpace ℝ (Fin d))) (CirclePower G d 0) :=
    ⟨⟨fun _ k => k.elim0, continuous_pi fun k => k.elim0⟩, fun _ _ => funext fun k => k.elim0⟩
  have hf : IsHomeomorph f.1 := isHomeomorph_iff_exists_inverse.2 ⟨f.1.continuous,
    fun _ => (fun i => Fin.elim0 i, WithTrivialAction.mk fun i => Fin.elim0 i),
    fun _ => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i),
    fun _ => funext fun i => Fin.elim0 i, continuous_const⟩
  obtain ⟨C', -, -⟩ := (D 0 0 0).exists_along (1 : (Fin 0 → G) →ₜ* (Fin 1 → G))
  obtain ⟨C, -, hC⟩ := C'.exists_homeomorph hf
  refine ⟨C, fun _ k => k.elim0, ?_⟩
  intro K P _ _ _ _ _ _ M hM hd τ T Ψ hΨ v w hw
  have hv : S.join ℤ (τ.TwistedKDegree d) w = PiTensorProduct.tprod ℤ v := by
    obtain rfl : w = fun i => PiTensorProduct.tprod ℤ fun _ => 0 := funext fun i => Fin.elim0 i
    exact (S.join_tprod ℤ _).trans (congrArg _ (funext fun k => k.elim0))
  have h₁ := (T.twisting 0).isBundleMapAlong_pullback _ (suspendedMap (S.inMap G) d)
  have hF : IsBundleMap (pulledTwisting (S.inMap G) T) (T.twisting 0) f.1 _ :=
    ⟨h₁.continuous_map, fun _ => funext fun k => k.elim0, h₁.map_act, fun u q =>
      (h₁.map_smul u q).trans (congrArg (· • _) (Subsingleton.elim _ _))⟩
  have hb : IsBundleMapAlong (MonoidHom.id _) (pulledTwisting (S.inMap G) T) (T.twisting 0) f.1 _ :=
    ⟨hF.continuous_map, hF.proj_map, hF.map_act, hF.map_smul⟩
  have hi : IsBundleMapAlong (MonoidHom.id _) (pulledTwisting (S.inMap G) T)
      (pulledTwisting (S.inMap G) T) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := isProperMap_suspendedMap (d := d) (S.inMap G)
  have hpull : ∀ y, hb.pullClass hf.isProperMap continuous_id y = pulledClass (S.inMap G) T y :=
    fun y => (h₁.pullClass_pullClass hp (map_continuous (S.inHom G)) hi isProperMap_id continuous_id
      hb hf.isProperMap continuous_id (fun _ => Subsingleton.elim _ _) (fun _ => rfl) y).symm.trans
        ((pullClass_self hi _).trans ((T.twisting 0).pullClass_eq_pullbackK0 _ _ hp y))
  let σ := trivialTwisting (Fin 0 → G) (WithTrivialAction (Fin 0 → G) PUnit.{1}) K
  obtain ⟨r, -⟩ := σ.surjective_proj default
  have hc := σ.exists_isSplitRepresentationClass (p := r) (π := 1) (fun _ => continuous_const)
    (fun u => by rw [Subsingleton.elim u 1, one_smul]; exact (σ.act_one r).symm)
    (1 : (Fin 0 → G) →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  obtain ⟨c, hc⟩ := hc
  have hx : (pulledTwisting (S.inMap G) T).augmentation
      (pulledClass (S.inMap G) T (Ψ 0 (PiTensorProduct.tprod ℤ v)).val) = 0 :=
    pullbackK0_mem_twistedK _ _ _ (alongK0_mem_twistedK _ _ (Ψ 0 (PiTensorProduct.tprod ℤ v)).2)
  have hy : hF.push hf.isOpenEmbedding
      (pulledClass (S.inMap G) T (Ψ 0 (PiTensorProduct.tprod ℤ v)).val) =
        (Ψ 0 (S.join ℤ (τ.TwistedKDegree d) w)).val :=
    (congrArg _ (hpull _).symm).trans ((push_pullClass hF hf hb _).trans
      (congrArg (fun t => (Ψ 0 t).val) hv.symm))
  exact (congrArg (C.IsImage (pulledTwisting (S.inMap G) T) (T.twisting 0)
    (pulledClass (S.inMap G) T (Ψ 0 (PiTensorProduct.tprod ℤ v)).val)) hy).mp (hC hM hd hc hF hx)

/-- **The tube of a surface** with several components lies over the restriction to the outgoing
circles, and takes exterior products of classes to those of their images along the tubes of the
components. -/
theorem exists_surfaceTube (hG : ∀ k, HasThomProducts (Fin k → G)) {D : ComponentTubes G d}
    (hD : ∀ g a b y k, (((D g a b).map.1 (y, 0)).1 k).1 =
      (SurfaceConnection.outMap G g a b).1 y.1 k) {p q : ℕ} (S : SurfaceType p q) :
    ∃ C : SurfaceTube G d S, (∀ y k, ((C.map.1 (y, 0)).1 k).1 = (S.outMap G).1 y.1 k) ∧
      IsProductTube D C := by
  obtain ⟨N, g, a, b, e, o⟩ := S
  induction N generalizing p q with
  | zero => exact exists_isProductTube_zero D e o
  | succ N ih =>
    obtain ⟨C', hC', hI'⟩ := ih (g := fun i => g i.succ) (a := fun i => a i.succ)
      (b := fun i => b i.succ) finSigmaFinEquiv finSigmaFinEquiv
    exact exists_isProductTube_succ hG hD e o hC' hI'

end surface

end FurtherNotions.SurfaceComponents
