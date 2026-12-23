/-
Links of the sphere seen in space from turned poles, and changes of the pole.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.PolePath
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SphereInvariant

/-!
# Views of a link of the sphere

A link of space is the view of a link of the sphere from a turned pole.  For values of isotopies
that do not see the point at infinity, moving the pole off the link gives between any two views
of a link one morphism, natural in motions and reparametrisations of the link.

## Main definitions and results

* `Lasagna.IsView`, `Lasagna.exists_view_family`;
* `Lasagna.changeView`, `Lasagna.changeView_eq`, `Lasagna.changeView_comp`;
* `Lasagna.changeView_comp_segTo`, `Lasagna.changeView_comp_atRest`.
-/

open scoped Manifold ContDiff
open Metric Knot CategoryTheory

noncomputable section

namespace Lasagna

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ}

/-- The link `M` of space is the link `L` of the sphere seen from the turned pole of `c`. -/
def IsView (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (c : EuclideanSpace ℝ (Fin 3)) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  M.toSphere = L.rotate (poleTurn c).symm

variable {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {c c' c'' : EuclideanSpace ℝ (Fin 3)} {M M' M'' N N' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

theorem IsView.apply (h : IsView L c M) (i : Fin n) (t : ℝ) :
    stereoInv (M i t) = Manifold.sphereEquiv (poleTurn c).symm (L i t) :=
  congrArg (fun L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n => L i t) h

/-- There is one view from a turned pole. -/
theorem IsView.unique (h : IsView L c M) (h' : IsView L c M') : M = M' :=
  toSphere_injective (h.trans h'.symm)

/-- A link misses the turned poles that it is seen from. -/
theorem IsView.poleOff (h : IsView L c M) : PoleOff L ∅ c :=
  ⟨fun i t e => stereoInv_ne_spherePole (M i t) (by
    rw [h.apply i t, e, ← Manifold.sphereEquiv_symm, Equiv.symm_apply_eq, poleTurn_spherePole]),
    Set.notMem_empty _⟩

/-- A moving link seen from moving poles off it gives a family in space. -/
theorem exists_view_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : P → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hU : Link.IsLinkFamily U)
    {γ : P → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hoff : ∀ p i t, U p i t ≠ turnedPole (γ p)) :
    ∃ Q : P → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      Link.IsLinkFamily Q ∧ ∀ p, IsView (U p) (γ p) (Q p) :=
  exists_family_toSphere_eq ((isLinkFamily_seen hU).comp (φ := fun p => (γ p, p))
    (hγ.prodMk contDiff_id)) fun p i t =>
      (seen_apply_ne_spherePole_iff U (γ p, p) i t).2 (hoff p i t)

/-- A link off a turned pole has a view from it. -/
theorem exists_view {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : PoleOff L S c) :
    ∃ M, IsView L c M := by
  obtain ⟨Q, -, hQ⟩ := exists_view_family (P := ℝ) (U := fun _ => L)
    (fun i => (L.contMDiff i).comp contMDiff_snd) (γ := fun _ => c) contDiff_const fun _ => h.1
  exact ⟨Q 0, hQ 0⟩

/-- Views of one oriented link from one pole are one oriented link. -/
theorem IsView.isReparametrization (h : IsView L c M) (h' : IsView L' c N)
    (hL : L'.IsReparametrization L) : N.IsReparametrization M := by
  obtain ⟨σ, θ, hσ⟩ := hL
  exact ⟨σ, θ, fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.1, fun t => stereoInv_injective (by
    rw [h.apply, h'.apply, (hσ i).2.2.2])⟩⟩

/-- Two views of a link are joined by a family of views. -/
theorem exists_family_views (h : IsView L c M) (h' : IsView L c' M') :
    ∃ (Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      Link.IsLinkFamily Q ∧ Q 0 = M ∧ Q 1 = M' ∧ ContDiff ℝ ∞ γ ∧ γ 0 = c ∧ γ 1 = c' ∧
        ∀ u, IsView L (γ u) (Q u) := by
  obtain ⟨γ, hγ, h0, h1, hoff⟩ := exists_path_poleOff Set.finite_empty h.poleOff h'.poleOff
  obtain ⟨Q, hQ, hv⟩ := exists_view_family (P := ℝ) (U := fun _ => L)
    (fun i => (L.contMDiff i).comp contMDiff_snd) hγ fun u => (hoff u).1
  exact ⟨Q, γ, hQ, (hv 0).unique (h0 ▸ h), (hv 1).unique (h1 ▸ h'), hγ, h0, h1, hv⟩

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C)

/-- The morphism between two views of a link, from moving the pole. -/
def changeView (h : IsView L c M) (h' : IsView L c' M') : Ψ.obj M ⟶ Ψ.obj M' :=
  Ψ.segTo (exists_family_views h h').choose_spec.choose_spec.1 0 1
    (exists_family_views h h').choose_spec.choose_spec.2.1
    (exists_family_views h h').choose_spec.choose_spec.2.2.1

variable {Ψ} (hΨ : SphereBlind Ψ)

/-- The link of the sphere seen from the poles, over their parameters. -/
theorem isLinkFamily_seenFrom (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Link.IsLinkFamily fun a : EuclideanSpace ℝ (Fin 3) => L.rotate (poleTurn a).symm :=
  (isLinkFamily_seen (P := ℝ) (U := fun _ => L) fun i => (L.contMDiff i).comp contMDiff_snd).comp
    (φ := fun a => (a, 0)) (contDiff_id.prodMk contDiff_const)

include hΨ

/-- **Every path of views has the value of the change of view.** -/
theorem changeView_eq {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hv : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsView L (γ u) (Q u)) (h0 : γ 0 = c) (h1 : γ 1 = c')
    (hM : Q 0 = M) (hM' : Q 1 = M') (h : IsView L c M) (h' : IsView L c' M') :
    changeView Ψ h h' = Ψ.segTo hQ 0 1 hM hM' := by
  obtain ⟨-, -, -, dγ, e0, e1, hv'⟩ := (exists_family_views h h').choose_spec.choose_spec
  exact hΨ.segTo_eq (isLinkFamily_seenFrom L) _ hQ dγ hγ (fun s _ => hv' s) hv
    (e0.trans h0.symm) (e1.trans h1.symm) _ _ _ _

/-- The change from a view to itself is the identity. -/
theorem changeView_self (h : IsView L c M) (h' : IsView L c M) :
    changeView Ψ h h' = 𝟙 _ := by
  have hc : Link.IsLinkFamily fun _ : ℝ => M := fun i => (M.contMDiff i).comp contMDiff_snd
  rw [changeView_eq hΨ hc (γ := fun _ => c) contDiff_const (fun _ _ => h) rfl rfl rfl rfl h h',
    Ψ.segTo_const hc fun _ => rfl]

/-- Changes of view compose. -/
theorem changeView_comp (h : IsView L c M) (h' : IsView L c' M') (h'' : IsView L c'' M'') :
    changeView Ψ h h' ≫ changeView Ψ h' h'' = changeView Ψ h h'' := by
  obtain ⟨-, -, -, d₁, s₁, f₁, v₁⟩ := (exists_family_views h h').choose_spec.choose_spec
  obtain ⟨-, -, -, d₂, s₂, f₂, v₂⟩ := (exists_family_views h' h'').choose_spec.choose_spec
  obtain ⟨-, -, -, d₃, s₃, f₃, v₃⟩ := (exists_family_views h h'').choose_spec.choose_spec
  exact hΨ.segTo_comp (isLinkFamily_seenFrom L) _ _ _ d₁ d₂ d₃ (fun s _ => v₁ s) (fun s _ => v₂ s)
    (fun s _ => v₃ s) (f₁.trans s₂.symm) (s₁.trans s₃.symm) (f₂.trans f₃.symm) _ _ _ _ _ _

/-- **Changes of view commute with motions of the link.** -/
theorem changeView_comp_segTo
    {U : ℝ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hU : Link.IsLinkFamily U)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    {A B : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hA : Link.IsLinkFamily A)
    (hB : Link.IsLinkFamily B) (va : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsView (U u) (α u) (A u))
    (vb : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsView (U u) (β u) (B u)) (hM : A 0 = M) (hM' : A 1 = M')
    (hN : B 0 = N) (hN' : B 1 = N') (h : IsView (U 0) (α 0) M) (h' : IsView (U 1) (α 1) M')
    (k : IsView (U 0) (β 0) N) (k' : IsView (U 1) (β 1) N') :
    changeView Ψ h k ≫ Ψ.segTo hB 0 1 hN hN' = Ψ.segTo hA 0 1 hM hM' ≫ changeView Ψ h' k' := by
  obtain ⟨-, -, -, d₁, s₁, f₁, v₁⟩ := (exists_family_views h k).choose_spec.choose_spec
  obtain ⟨-, -, -, d₄, s₄, f₄, v₄⟩ := (exists_family_views h' k').choose_spec.choose_spec
  exact hΨ.segTo_comp_eq (isLinkFamily_seen hU) _ hB hA _
    (d₁.prodMk contDiff_const) (hβ.prodMk contDiff_id) (hα.prodMk contDiff_id)
    (d₄.prodMk contDiff_const) (w₁ := fun s => (_, 0)) (w₂ := fun s => (β s, s))
    (w₃ := fun s => (α s, s)) (w₄ := fun s => (_, 1))
    (fun s _ => (v₁ s :)) vb va (fun s _ => (v₄ s :))
    (Prod.ext f₁ rfl) (Prod.ext s₄.symm rfl) (Prod.ext s₁ rfl) (Prod.ext f₄.symm rfl)
    _ _ _ _ _ _ _ _

/-- **Changes of view commute with changes of parameters of the link.** -/
theorem changeView_comp_atRest (h : IsView L c M) (h' : IsView L c' M') (k : IsView L' c N)
    (k' : IsView L' c' N') (hL : L'.IsReparametrization L) :
    changeView Ψ h h' ≫ Ψ.map (Link.Isotopy.atRest (h'.isReparametrization k' hL)) =
      Ψ.map (Link.Isotopy.atRest (h.isReparametrization k hL)) ≫ changeView Ψ k k' := by
  obtain ⟨Q', γ, hQ', a', b', hγ, h0, h1, hv'⟩ := exists_family_views k k'
  have hoff : ∀ u i t, L i t ≠ turnedPole (γ u) := fun u i t e => by
    obtain ⟨σ, θ, hσ⟩ := hL
    exact (hv' u).poleOff.1 (σ i) (θ i t) (((hσ i).2.2.2 t).symm.trans e)
  obtain ⟨Q, hQ, hv⟩ := exists_view_family (P := ℝ) (U := fun _ => L)
    (fun i => (L.contMDiff i).comp contMDiff_snd) hγ hoff
  have a : Q 0 = M := (hv 0).unique (h0 ▸ h)
  have b : Q 1 = M' := (hv 1).unique (h1 ▸ h')
  rw [changeView_eq hΨ hQ hγ (fun u _ => hv u) h0 h1 a b h h',
    changeView_eq hΨ hQ' hγ (fun u _ => hv' u) h0 h1 a' b' k k']
  refine Ψ.segTo_comp_map_atRest hQ hQ' a b a' b' _ _ fun p i s j u e => ?_
  have e' : L i s = L' j u := (Manifold.sphereEquiv (poleTurn c).symm).injective
    ((h.apply i s).symm.trans ((congrArg stereoInv e).trans (k.apply j u)))
  exact stereoInv_injective (by rw [(hv p).apply, (hv' p).apply, e'])

end Lasagna

end
