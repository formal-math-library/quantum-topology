/-
Path transports on the powers of a homology cylinder.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder
import Canon.Lemmas.FurtherTheory.HomologyCylinders.BottomExtension

/-!
# Nilpotent representations of the powers of a homology cylinder

A homology cylinder takes the flat bundles of the bottom surface with a nilpotent structure group to
those of the top surface.  For a power of a cylinder this map is the power of the map.

## Main results

* `FurtherTheory.HomologyCylinders.exists_eq_gauge_of_bottom`: the bundle over the bottom determines
  the bundle over the cylinder.
* `FurtherTheory.HomologyCylinders.exists_gauge_top_pow`: the bundles over the tops of the powers.
-/

open FiniteTypeFoundations CylinderLie Set

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ} {H : Type} [Group H]

/-- **The transport on a homology cylinder is determined by the bottom**, up to a gauge
transformation, if the group is nilpotent. -/
theorem exists_eq_gauge_of_bottom (hg : 1 ≤ g) {N : Cobordism g g} (hN : N.IsHomologyCylinder)
    {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥) {t t' : PathTransport N.carrier H}
    {k : standardSurface g → H} (h : t.comap N.bottom = (t'.comap N.bottom).gauge k) :
    ∃ k' : N.carrier → H, t = t'.gauge k' := by
  have := N.connectedSpace
  have := N.isTopologicalManifold.locallyPathConnectedSpace
  have := N.isTopologicalManifold.pathConnectedSpace
  obtain ⟨p, -, μ, -⟩ := exists_push_standardSurface hg
  have h1 : ∀ c, t.holonomyHom (N.bottom p) (FundamentalGroup.map N.bottom p c) =
      (k p)⁻¹ * t'.holonomyHom (N.bottom p) (FundamentalGroup.map N.bottom p c) * k p := fun c => by
    have h2 := PathTransport.holonomyHom_gauge (t'.comap N.bottom) k p c
    rwa [← h, FusionFieldTheory.holonomyHom_comap, FusionFieldTheory.holonomyHom_comap] at h2
  have h3 := (existsUnique_hom_bottom hN μ.symm hH
    ((t.holonomyHom (N.bottom p)).comp (FundamentalGroup.map N.bottom p))).unique rfl
    (y₂ := (t'.gauge fun _ => k p).holonomyHom (N.bottom p)) (MonoidHom.ext fun c =>
      (PathTransport.holonomyHom_gauge t' (fun _ => k p) _ _).trans (h1 c).symm)
  obtain ⟨l, hl⟩ := FiniteGauge.exists_eq_gauge_of_holonomyHom_eq (t'.gauge fun _ => k p) t _ h3
  exact ⟨_, hl.trans (PathTransport.gauge_gauge t' _ _)⟩

/-- **Transports on the powers of a homology cylinder.**  Let the transports `τ n` and `τ (n + 1)`
of `F_g` extend together over the cylinder `x`, from the bottom and from the top.  Then a transport
on the power `x ^ n` which is `τ 0` on the bottom is `τ n` on the top, up to a gauge
transformation. -/
theorem exists_gauge_top_pow (hg : 1 ≤ g) {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥)
    {x : Cylinder g} {N : Cobordism g g} (hN : Quot.mk _ N = x.1)
    {τ : ℕ → PathTransport (standardSurface g) H}
    (hτ : ∀ n, ∃ t : PathTransport N.carrier H, t.comap N.bottom = τ n ∧ t.comap N.top = τ (n + 1))
    (n : ℕ) {K : Cobordism g g} (hK : Quot.mk _ K = (x ^ n).1) {t : PathTransport K.carrier H}
    (ht : t.comap K.bottom = τ 0) : ∃ k : standardSurface g → H, t.comap K.top = (τ n).gauge k := by
  have hcyl : N.IsHomologyCylinder := by
    obtain ⟨M, hM, hM'⟩ := x.2
    exact YkEquivalent.isHomologyCylinder (k := 0) (hM.trans hN.symm ▸ .refl _) hM'
  -- equivalent cobordisms have the same transports
  have hmk : ∀ {A B : Cobordism g g}, (Quot.mk _ A : CobordismClass g g) = Quot.mk _ B →
      ∀ t : PathTransport B.carrier H, ∃ s : PathTransport A.carrier H,
        s.comap A.bottom = t.comap B.bottom ∧ s.comap A.top = t.comap B.top := fun h t => by
    obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq h
    exact ⟨t.comap (F : C(_, _)), PathTransport.ext' fun p => t.toFun_congr _ _ fun _ => hF _,
      PathTransport.ext' fun p => t.toFun_congr _ _ fun _ => hF _⟩
  induction n generalizing K with
  | zero =>
    obtain ⟨s, hs, hs'⟩ := hmk (A := Cobordism.identity g) (hK.trans (by rw [pow_zero]; rfl)).symm t
    let F : (Cobordism.identity g).bottom.Homotopy (Cobordism.identity g).top :=
      { toFun := fun q => (q.2, ⟨2 * (q.1 : ℝ) - 1, by linarith [q.1.2.1], by linarith [q.1.2.2]⟩)
        continuous_toFun := by fun_prop
        map_zero_left := fun q => by
          show _ = productParam g (modelBottom g g q)
          rw [productParam_bottom]
          exact Prod.ext rfl (Subtype.ext (by norm_num))
        map_one_left := fun q => by
          show _ = productParam g (modelTop g g q)
          rw [productParam_top]
          exact Prod.ext rfl (Subtype.ext (by norm_num)) }
    exact ⟨_, hs'.symm.trans ((s.comap_eq_gauge_of_homotopy F).trans
      (congrArg (PathTransport.gauge · _) (hs.trans ht)))⟩
  | succ n ih =>
    obtain ⟨L, hL, -⟩ := (x ^ n).2
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N L
    obtain ⟨s, hs, hs'⟩ := hmk (A := P) ((CobordismClass.comp_mk hP).symm.trans
      ((congrArg₂ CobordismClass.comp hN hL).trans (hK.trans (by rw [pow_succ]; rfl)).symm)) t
    obtain ⟨i, j, -, -, -, hij, htop, hbot, -⟩ := hP
    obtain ⟨k, hk⟩ := ih hL (t := s.comap j) (((s.comap_comp j L.bottom).symm.trans
      (congrArg s.comap (ContinuousMap.ext fun q => (hbot q).symm))).trans (hs.trans ht))
    obtain ⟨t', h1, h2⟩ := hτ n
    obtain ⟨k', hk'⟩ := exists_eq_gauge_of_bottom hg hcyl hH (t := s.comap i) (t' := t') (k := k)
      (by
        rw [h1, ← hk, ← s.comap_comp, ← s.comap_comp]
        exact congrArg s.comap (ContinuousMap.ext fun q => (hij _ _).2 ⟨q, rfl, rfl⟩))
    refine ⟨k' ∘ N.top, hs'.symm.trans ?_⟩
    rw [← h2, ← PathTransport.comap_gauge, ← hk', ← s.comap_comp]
    exact congrArg s.comap (ContinuousMap.ext fun q => htop q)

end FurtherTheory.HomologyCylinders

end
