/-
Copies in the transitive system of the complexes of related families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CopiedStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CopiedTriangles

/-!
# Copies in the system of related families of circles

When the maps of a rule are the same over biholomorphic marked surfaces, so are their classes.  So
in the transitive system of the complexes of related families of circles, the identification of a
path with its copy over a biholomorphic marked surface is the class of the identity of the chains.

## Main definition

* `FurtherProofs.FloerNaturality.IsCopy.hom`: the class of the identity, for copies.

## Main results

* `FurtherProofs.FloerNaturality.IsRuleHom.copy_comp`: the classes of the maps of a rule.
* `FurtherProofs.FloerNaturality.vertexIso_eq_homMk_id`: copies in the transitive system.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (withCircles)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Copy

variable {D : PointedDiagram} {S : Set D.Generator} {Z Z' : MarkedSurface D.Surface}

/-- Each path with its data has a copy over a biholomorphic marked surface. -/
theorem IsCopy.exists_pathDatum
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}
    {P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z'.Carrier D.d)}
    (h : IsCopy P P') (r : PathDatum S Z) : ∃ r' : PathDatum S Z', IsCopy r.2.1 r'.2.1 := by
  obtain ⟨K, hK⟩ := h.exists_isCopy r.2.1
  exact ⟨⟨r.1, K, hK.isPath r.2.2.1, hK.isLowRegular r.2.2.2⟩, hK⟩

/-- The class of the identity of the chains, between the complexes of copies. -/
abbrev IsCopy.hom (m : Fin D.k) (f : Flavour) {r : PathDatum S Z} {r' : PathDatum S Z'}
    (h : IsCopy r.2.1 r'.2.1) : lowComplex m f S Z r.2.1 ⟶ lowComplex m f S Z' r'.2.1 :=
  VariableComplex.homMk (C := lowComplex m f S Z r.2.1) (C' := lowComplex m f S Z' r'.2.1)
    (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) (h.isEquivariantChainMap_id m)

end Copy

section Rule

variable {N : ℕ} {M : MultiDiagram N} {a b a' b' : Fin N} {hab : a ≠ b} {hab' : a' ≠ b'}
  {m : Fin M.k} {f : Flavour} {S : Set (M.Generator a b)} {S' : Set (M.Generator a' b')}
  {V : ∀ Z : MarkedSurface M.Surface, MultiAnalyticData M → MarkedPath Z → MarkedPath Z →
    ((S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) → Prop} {hk : M.k = 1}
  {hS : IsDiscSetting (M.pair a b hab) f S} {hS' : IsDiscSetting (M.pair a' b' hab') f S'}
  {g : PathMaps hab hab' m f S S'} {X Y : MarkedSurface M.Surface}

/-- **The classes of the maps of a rule are the same over biholomorphic marked surfaces** when the
maps are. -/
theorem IsRuleHom.copy_comp (hg : IsRuleHom m V hk hS hS' g) (hV : HasMaps hab hab' V)
    (hcopy : ∀ {Δ} {P R : MarkedPath X} {P' R' : MarkedPath Y} {φ}, IsCopy P P' → IsCopy R R' →
      V X Δ P R φ → V Y Δ P' R' φ) {r : PathDatum (D := M.pair a b hab) S X}
    {r' : PathDatum (D := M.pair a b hab) S Y} {q : PathDatum (D := M.pair a' b' hab') S' X}
    {q' : PathDatum (D := M.pair a' b' hab') S' Y} (h : IsCopy r.2.1 r'.2.1)
    (h' : IsCopy q.2.1 q'.2.1) : IsCopy.hom (D := M.pair a b hab) m f h ≫ g Y r' q' =
      g X r q ≫ IsCopy.hom (D := M.pair a' b' hab') m f h' := by
  obtain ⟨Δ, r₀, q₀, φ, hr, hq, hφ⟩ := hV X
  obtain ⟨r₁, hr₁⟩ := IsCopy.exists_pathDatum (D := M.pair a b hab) h r₀
  obtain ⟨q₁, hq₁⟩ := IsCopy.exists_pathDatum (D := M.pair a' b' hab') h' q₀
  obtain ⟨h₀, e₀⟩ := hg.eq_homMk hr hq hφ
  obtain ⟨h₁, e₁⟩ := hg.eq_homMk (IsCopy.isPath (D := M.pair a b hab) hr₁ hr)
    (IsCopy.isPath (D := M.pair a' b' hab') hq₁ hq) (hcopy hr₁ hq₁ hφ)
  have c : g X r₀ q₀ ≫ IsCopy.hom (D := M.pair a' b' hab') m f hq₁ =
      IsCopy.hom (D := M.pair a b hab) m f hr₁ ≫ g Y r₁ q₁ := by
    rw [e₀, e₁]
    rfl
  rw [← hg.conj_eq r r₀ q q₀, ← hg.conj_eq r' r₁ q' q₁]
  exact ((CommSq.mk (pathIso_comp_of_isCopy (D := M.pair a b hab) m hk hS h hr₁)).horiz_comp
    ((CommSq.mk c).horiz_comp
      ⟨pathIso_comp_of_isCopy (D := M.pair a' b' hab') m hk hS' hq₁ h'⟩)).w.symm

end Rule

/-- **Copies in the transitive system**: the identification of a path with its copy over a
biholomorphic marked surface is the class of the identity of the chains. -/
theorem vertexIso_eq_homMk_id {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
    {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (v : CircleVertex m f S Q a₀ b₀) {Z : MarkedSurface E.Surface}
    (q : CirclePath S v.isLower v.isUpper v.crosses Z) (h : IsCopy v.path.2.1 q.2.1) :
    ∃ h, (vertexIso hQ hR v { v with surface := Z, path := q }).hom =
      VariableComplex.homMk (C := circleComplex m f v.path) (C' := circleComplex m f q)
        (LinearMap.id (R := ZMod 2)
          (M := {x : (withCircles v.isLower v.isUpper v.crosses).Generator |
            x.1 ∈ S v.lower v.upper} × f.levels →₀ ZMod 2)) h := by
  refine ⟨IsCopy.isEquivariantChainMap_id (D := withCircles v.isLower v.isUpper v.crosses) m h,
    (vertexIso_hom_eq_iff hQ hR).2 (.of_forall fun p h₁ h₂ _ _ Y ha hb hx t => ?_)⟩
  have hy := h₂.choose.crosses 1 2 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S v.isLower hb hy v.surface) := nonempty_pathDatum _ _
  obtain ⟨r', hr⟩ := IsCopy.exists_pathDatum (D := withCircles v.isLower hb hy) h r
  have hs := h₂.isStrong (i := 1) (j := 2) (ha := v.isLower) (hb := hb) (hx := hy) (by simp)
    (by simp)
  obtain ⟨h₀, e⟩ := transport_eq_homMk_id_of_intertwinesPaths (D := withCircles v.isLower hb hy) m f
    h₂.choose_spec.one hs.1 hs.2 hr.holomorphic copyMap_map hr.intertwinesPaths
  have H := h₁.choose_spec
  have hg := isRuleHom_upperMaps h₁.choose (i := 0) (j := 1) (l := 2) (hij := by decide)
    (hjl := by decide) (hil := by decide) (hk := H.one) (hS := H.isDiscSetting rfl (by simp) _)
    (hS' := H.isDiscSetting rfl (by simp) _) h₁
  refine comp_potential_of_comp h₁ h₂ t r r' ?_
  rw [e]
  exact hg.copy_comp (H.hasMaps_upper (by simp) (by simp))
    (fun hP hR => isUpperRule_of_isCopy H.one (by decide) (by decide) (by decide) hP hR) h hr

end FurtherProofs.FloerNaturality
