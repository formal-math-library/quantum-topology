/-
Surfaces with one carrier and agreeing orientations.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.OpensAgree
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Surfaces with the same points

Two framed oriented surfaces of a vector space with the same points have the same positive bases
as soon as on every connected part their orientations agree at one point.  The agreement may be
read off two positive bases with a common second vector, whose first vectors lie on the same side
of a linear form that vanishes on the second one.

## Main results

* `Lasagna.Surface.frames_eq_of_carrier_eq`: equal positive bases.
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace Lasagna

variable {n : ℕ}

/-- Two surfaces agree at a point: they have positive bases there with a common second vector and
first vectors on the same side of a form that vanishes on it. -/
def Surface.AgreeAt (S S' : Surface (𝓡 n) (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (u u' v : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
    ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)) ×
      TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n))) ∈ S.frames ∧
    ((⟨y, u'⟩, ⟨y, v⟩) : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)) ×
      TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n))) ∈ S'.frames ∧
    ℓ v = 0 ∧ 0 < ℓ u ∧ 0 < ℓ u'

theorem Surface.AgreeAt.symm {S S' : Surface (𝓡 n) (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (h : S.AgreeAt S' y) : S'.AgreeAt S y := by
  obtain ⟨u, u', v, ℓ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨u', u, v, ℓ, h2, h1, h3, h5, h4⟩

/-- **Equal positive bases** for surfaces with the same points that agree on every connected
part. -/
theorem Surface.frames_eq_of_carrier_eq {S S' : Surface (𝓡 n) (EuclideanSpace ℝ (Fin n))}
    (hc : S.carrier = S'.carrier)
    (h : ∀ x ∈ S.carrier, ∃ C ⊆ S.carrier, IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, S.AgreeAt S' y) :
    S.frames = S'.frames := by
  suffices key : ∀ {S S' : Surface (𝓡 n) (EuclideanSpace ℝ (Fin n))}, S.carrier = S'.carrier →
      (∀ x ∈ S.carrier, ∃ C ⊆ S.carrier, IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, S.AgreeAt S' y) →
      S.frames ⊆ S'.frames by
    refine (key hc h).antisymm (key hc.symm fun x hx => ?_)
    obtain ⟨C, h1, h2, h3, y, hy, h4⟩ := h x (hc ▸ hx)
    exact ⟨C, hc ▸ h1, h2, h3, y, hy, h4.symm⟩
  clear h hc S S'
  intro S S' hc h
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hinj, hd, -, -, -, hcar, -, hfr, -⟩ :=
    S.exists_parametrization'
  obtain ⟨X', _, _, _, _, _, oX', i', ν', hi', hinj', hd', -, -, -, hcar', -, hfr', -⟩ :=
    S'.exists_parametrization'
  have : IsManifold (𝓡∂ 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 2) 1 X' := IsManifold.of_le (n := ∞) (by simp)
  have hex : ∀ s, ∃ s', i' s' = i s := fun s => by
    have hm : i s ∈ S'.carrier := hc ▸ hcar ▸ mem_range_self s
    rwa [hcar'] at hm
  choose Φ hΦ using hex
  have hΦs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Φ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (j' := i') hi' hinj' hd' (g := i) hi hΦ
  have hchain : ∀ s w, (mfderiv (𝓡∂ 2) (𝓡 n) i' (Φ s) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s w) :
      EuclideanSpace ℝ (Fin n)) = mfderiv (𝓡∂ 2) (𝓡 n) i s w := fun s w => by
    have h1 := mfderiv_comp_apply s (g := i') (f := Φ) (hi'.mdifferentiableAt (by simp))
      (hΦs.mdifferentiableAt (by simp)) w
    rw [show i' ∘ Φ = i from funext hΦ] at h1
    exact h1.symm
  have hbij : ∀ s, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s) := fun s =>
    have hinj : Injective (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s).toLinearMap) := fun v w e =>
      hd s ((hchain s v).symm.trans ((congrArg _ e).trans (hchain s w)))
    ⟨hinj, (LinearMap.injective_iff_surjective (f := show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) from (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s).toLinearMap)).1 hinj⟩
  let o₂ : Manifold.Orientation (𝓡∂ 2) X := oX'.comap Φ (hΦs.of_le (by simp)) hbij
  -- where the two orientations agree, the positive bases do
  have hpull : ∀ s (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s))
      (b' : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (Φ s))),
      (∀ j, mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s (b j) = b' j) →
      (b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o₂.toFun s) ↔
        b'.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (Φ s))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX'.toFun (Φ s))) := by
    intro s b₀ b₀' hb
    let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b₀
    let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b₀'
    obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap oX' Φ (hΦs.of_le (by simp)) hbij s
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
    set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    have hbL : b.map L = b' := Basis.eq_of_apply_eq fun j => (hA (b₀ j)).trans (hb j)
    have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L
        (b.reindex σ.symm).orientation =
        _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm b'.orientation := by
      rw [← Basis.orientation_map, ← Basis.orientation_reindex, ← hbL]
      congr 1
    have e1 : ∀ (x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
        c.orientation = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ x ↔
          (c.reindex σ.symm).orientation = x := fun x c => by
      rw [Basis.orientation_reindex, ← _root_.Orientation.reindex_symm, Equiv.symm_apply_eq]
    refine (e1 _ b).trans (Iff.trans ?_ (e1 _ b').symm)
    rw [Basis.orientation_reindex b', ← key]
    have hA'' := (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hA'
    refine ⟨fun e => (congrArg _ e).trans hA'', fun e => ?_⟩
    exact (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L).injective
      (e.trans hA''.symm)
  have hagree : ∀ s, oX.toFun s = o₂.toFun s := fun s => by
    obtain ⟨C, hC, hCp, hsC, y, hyC, u, u', v, ℓ, hp, hp', hv, hu, hu'⟩ :=
      h (i s) (hcar ▸ mem_range_self s)
    have hpre : IsPreconnected (i ⁻¹' C) := by
      have he := (hi.continuous.isClosedEmbedding hinj).isInducing
      rw [← he.isPreconnected_image, image_preimage_eq_of_subset (hcar ▸ hC)]
      exact hCp
    rw [hfr] at hp
    obtain ⟨s₀, b, hb, hbe⟩ := hp
    rw [hfr'] at hp'
    obtain ⟨s₀', b', hb', hbe'⟩ := hp'
    have hy : i s₀ = y := (congrArg (fun p : _ × _ => p.1.proj) hbe).symm
    have hy' : i' s₀' = y := (congrArg (fun p : _ × _ => p.1.proj) hbe').symm
    obtain rfl : Φ s₀ = s₀' := hinj' ((hΦ s₀).trans (hy.trans hy'.symm))
    let snd : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
      fun w => w.2
    have hb0 : u = mfderiv (𝓡∂ 2) (𝓡 n) i s₀ (b 0) := congrArg (fun p => snd p.1) hbe
    have hb1 : v = mfderiv (𝓡∂ 2) (𝓡 n) i s₀ (b 1) := congrArg (fun p => snd p.2) hbe
    have hb0' : u' = mfderiv (𝓡∂ 2) (𝓡 n) i' (Φ s₀) (b' 0) := congrArg (fun p => snd p.1) hbe'
    have hb1' : v = mfderiv (𝓡∂ 2) (𝓡 n) i' (Φ s₀) (b' 1) := congrArg (fun p => snd p.2) hbe'
    -- the basis carried to the second parametrisation, and its change to the second basis
    let c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := (show Basis (Fin 2) ℝ
      (EuclideanSpace ℝ (Fin 2)) from b).map (LinearEquiv.ofBijective
        (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s₀).toLinearMap) (hbij s₀))
    have hc' : ∀ j, mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s₀ (b j) = c j := fun j => rfl
    have hc1 : c 1 = b' 1 := hd' (Φ s₀)
      ((congrArg _ (hc' 1).symm).trans ((hchain s₀ (b 1)).trans (hb1.symm.trans hb1')))
    have hor : c.orientation = (show Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) from b').orientation := by
      let bb : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b'
      refine (Basis.orientation_eq_iff_det_pos c bb).2 ?_
      have hrep : (bb 0 : EuclideanSpace ℝ (Fin 2)) = c.repr (bb 0) 0 • c 0 + c.repr (bb 0) 1 • c 1 := by
        conv_lhs => rw [← c.sum_repr (bb 0), Fin.sum_univ_two]
      have hα : 0 < c.repr (bb 0) 0 := by
        let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          mfderiv (𝓡∂ 2) (𝓡 n) i' (Φ s₀)
        have h0 : ℓ (D (c 0)) = ℓ u :=
          congrArg ℓ ((congrArg D (hc' 0).symm).trans ((hchain s₀ (b 0)).trans hb0.symm))
        have h1 : ℓ (D (c 1)) = 0 :=
          (congrArg ℓ ((congrArg D hc1).trans hb1'.symm)).trans hv
        have h2 : ℓ u' = c.repr (bb 0) 0 * ℓ u := by
          rw [hb0', show mfderiv (𝓡∂ 2) (𝓡 n) i' (Φ s₀) (b' 0) = D (bb 0) from rfl]
          conv_lhs => rw [hrep, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h0, h1]
          simp
        exact pos_of_mul_pos_left (h2 ▸ hu') hu.le
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp only [Basis.toMatrix_apply]
      rw [show bb 1 = c 1 from hc1.symm]
      simp [hα]
    have heq₀ : oX.toFun s₀ = o₂.toFun s₀ := by
      have h2 := (hpull s₀ b c hc').2 (hor.trans hb')
      exact (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s₀) _).injective (hb.symm.trans h2)
    by_contra hne
    have hs2 := (Manifold.Orientation.toFun_eq_or_eq_neg oX o₂ s).resolve_left hne
    obtain ⟨x, -, hx, hx'⟩ := hpre _ _ (Manifold.Orientation.isOpen_setOf_eq oX o₂)
      (Manifold.Orientation.isOpen_setOf_eq_neg oX o₂)
      (fun x _ => Manifold.Orientation.toFun_eq_or_eq_neg oX o₂ x)
      ⟨s₀, by rw [mem_preimage, hy]; exact hyC, heq₀⟩ ⟨s, hsC, hs2⟩
    exact Module.Ray.ne_neg_self _ (hx.symm.trans hx')
  intro p hp
  rw [hfr] at hp
  obtain ⟨s, b, hb, rfl⟩ := hp
  let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (Φ s)) := (show Basis (Fin 2) ℝ
    (EuclideanSpace ℝ (Fin 2)) from b).map (LinearEquiv.ofBijective
      (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s).toLinearMap) (hbij s))
  refine hfr'.ge ⟨Φ s, c, (hpull s b c fun j => rfl).1 (hagree s ▸ hb), Prod.ext ?_ ?_⟩
  · exact Bundle.TotalSpace.ext (hΦ s).symm (heq_of_eq (hchain s (b 0)).symm)
  · exact Bundle.TotalSpace.ext (hΦ s).symm (heq_of_eq (hchain s (b 1)).symm)

end Lasagna

end
