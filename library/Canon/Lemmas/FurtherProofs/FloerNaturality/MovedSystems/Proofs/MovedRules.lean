/-
The triangle maps of changes of circles are natural for diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough

/-!
# Changes of circles and diffeomorphisms

A diffeomorphism `X` of the surface carries several families of circles, their generators and data.
The triangle maps of a change of circles with a top generator in the corner, over the marked
surfaces, are carried to those of the images.

## Main results

* `FurtherProofs.FloerNaturality.isUpperRule_through_iff`,
  `FurtherProofs.FloerNaturality.isLowerRule_through_iff`: the triangle maps.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Relabellings one after the other. -/
theorem relabel_trans {R G G₁ G₂ : Type*} [CommRing R] (L : Set ℤ) (e : G ≃ G₁) (e₁ : G₁ ≃ G₂) :
    relabel R L (e.trans e₁) = relabel R L e₁ ∘ₗ relabel R L e :=
  Finsupp.lmapDomain_comp R R (Prod.map e id) (Prod.map e₁ id)

/-- Maps correspond to each other after two relabellings when they do so after the second, for the
map that corresponds after the first. -/
theorem comp_relabel_iff {R G G₁ G₂ H H₁ H₂ : Type*} [CommRing R] {L : Set ℤ} {e : G ≃ G₁}
    {e₁ : G₁ ≃ G₂} {g : G ≃ G₂} (hg : g = e.trans e₁) {e' : H ≃ H₁} {e₁' : H₁ ≃ H₂} {g' : H ≃ H₂}
    (hg' : g' = e'.trans e₁') {φ : (G × L →₀ R) →ₗ[R] (H × L →₀ R)}
    {ψ : (G₁ × L →₀ R) →ₗ[R] (H₁ × L →₀ R)} (h : ψ ∘ₗ relabel R L e = relabel R L e' ∘ₗ φ)
    {χ : (G₂ × L →₀ R) →ₗ[R] (H₂ × L →₀ R)} :
    χ ∘ₗ relabel R L g = relabel R L g' ∘ₗ φ ↔ χ ∘ₗ relabel R L e₁ = relabel R L e₁' ∘ₗ ψ := by
  rw [hg, hg', relabel_trans, relabel_trans, ← LinearMap.comp_assoc, LinearMap.comp_assoc φ, ← h,
    ← LinearMap.comp_assoc]
  exact LinearMap.cancel_right (bijective_relabel e).surjective

variable {N : ℕ} {M : MultiDiagram N} {X : MarkedSurface M.Surface} (Y : MarkedSurface X.Carrier)

/-- Data are carried one after the other. -/
theorem markedMultiData_through (Δ : MultiAnalyticData M) :
    markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ) =
      markedMultiData (markedThrough X Y) Δ := by
  have h1 : (markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ)).marked =
      (markedMultiData (markedThrough X Y) Δ).marked := image_image _ _ _
  have h2 : (markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ)).nearDiagonal =
      (markedMultiData (markedThrough X Y) Δ).nearDiagonal :=
    (image_image _ _ _).trans (image_congr fun x _ => (map_through X Y x).symm)
  have h3 : (markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ)).metric =
      (markedMultiData (markedThrough X Y) Δ).metric := by
    refine eq_metric_markedData (D := M.pair _ _ (zero_ne_one_index M)) (Y := markedThrough X Y)
      (A := Δ.pairData _ _ _) fun x v w => ?_
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (g := Y.map)
      (f := X.map) x ((Y.map.contMDiff _).mdifferentiableAt (by simp))
      ((X.map.contMDiff _).mdifferentiableAt (by simp))
    have hv : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (markedThrough X Y).map x u) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map (X.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x u) :=
      fun u => ContinuousLinearMap.ext_iff.1 hc u
    have h := (metric_markedData (D := (markedMulti M X).pair _ _ (zero_ne_one_index M)) Y
      ((markedMultiData X Δ).pairData _ _ _) (X.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w)).trans
        (metric_markedData (D := M.pair _ _ (zero_ne_one_index M)) X (Δ.pairData _ _ _) x v w)
    rw [← hv, ← hv] at h
    exact h
  generalize markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ) = Δ₁ at h1 h2 h3
  generalize markedMultiData (markedThrough X Y) Δ = Δ₂ at h1 h2 h3
  obtain ⟨_, _, _, _, _, _, _⟩ := Δ₁
  obtain ⟨_, _, _, _, _, _, _⟩ := Δ₂
  obtain rfl := h1
  obtain rfl := h2
  obtain rfl := h3
  rfl

/-- The generators are carried one after the other. -/
theorem markedPoint_through {a b : Fin N} (x : M.Generator a b) :
    markedPoint (markedMulti M X) Y a b (markedPoint M X a b x) =
      markedPoint M (markedThrough X Y) a b x :=
  Subtype.ext (map_through X Y x.1).symm

variable {a b a' b' : Fin N} {f : Flavour} {S : Set (M.Generator a b)}
  {S' : Set (M.Generator a' b')}
  {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
  {ψ : (markedPoint M X a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (markedPoint M X a' b' '' S' × f.levels →₀ ZMod 2)}

/-- Maps with a property that are read over the one marked surface as one map are read over the
other as the corresponding map. -/
theorem exists_isReadOn_through_iff (h : IsReadOn X φ ψ)
    (C : ∀ {U : Set ((markedMulti M (markedThrough X Y)).Generator a b)}
      {U' : Set ((markedMulti M (markedThrough X Y)).Generator a' b')},
      ((U × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (U' × f.levels →₀ ZMod 2)) → Prop) :
    (∃ χ, C χ ∧ IsReadOn (markedThrough X Y) φ χ) ↔
      ∃ χ, C χ ∧ IsReadOn (M := markedMulti M X) Y ψ χ := by
  have key : ∀ {U : Set ((markedMulti M (markedThrough X Y)).Generator a b)}
      {U' : Set ((markedMulti M (markedThrough X Y)).Generator a' b')} (e : S ≃ U) (e' : S' ≃ U')
      (_ : markedPoint (markedMulti M X) Y a b '' (markedPoint M X a b '' S) = U)
      (_ : markedPoint (markedMulti M X) Y a' b' '' (markedPoint M X a' b' '' S') = U')
      (_ : ∀ x, (e x).1 = markedPoint M (markedThrough X Y) a b x)
      (_ : ∀ x, (e' x).1 = markedPoint M (markedThrough X Y) a' b' x),
      (∃ χ : (U × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (U' × f.levels →₀ ZMod 2), C χ ∧
        χ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ) ↔
        ∃ χ, C χ ∧ IsReadOn (M := markedMulti M X) Y ψ χ := by
    rintro _ _ e e' rfl rfl he he'
    exact exists_congr fun χ => and_congr_right fun _ => comp_relabel_iff
      (e := (markedPoint M X a b).image S) (e₁ := (markedPoint (markedMulti M X) Y a b).image _)
      (e' := (markedPoint M X a' b').image S')
      (e₁' := (markedPoint (markedMulti M X) Y a' b').image _)
      (Equiv.ext fun x => Subtype.ext ((he x).trans (markedPoint_through Y x.1).symm))
      (Equiv.ext fun x => Subtype.ext ((he' x).trans (markedPoint_through Y x.1).symm)) h
  exact key ((markedPoint M (markedThrough X Y) a b).image S)
    ((markedPoint M (markedThrough X Y) a' b').image S')
    ((image_image _ _ _).trans (image_congr fun x _ => markedPoint_through Y x))
    ((image_image _ _ _).trans (image_congr fun x _ => markedPoint_through Y x))
    (fun _ => rfl) fun _ => rfl

section Rules

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Y} {m : Fin M.k} {S : ∀ a b : Fin N, Set (M.Generator a b)}
  {i j l : Fin N} {Δ : MultiAnalyticData M}

/-- **Changes of the upper circles are natural** for diffeomorphisms. -/
theorem isUpperRule_through_iff {hjl : j ≠ l} {P R : MarkedPath (markedThrough X Y)}
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {ψ : (markedPoint M X i j '' S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M X i l '' S i l × f.levels →₀ ZMod 2)} (h : IsReadOn X φ ψ) :
    IsUpperRule hjl m f S (markedThrough X Y) Δ P R φ ↔ IsUpperRule (M := markedMulti M X) hjl m f
      (fun a b => markedPoint M X a b '' S a b) Y (markedMultiData X Δ) P R ψ := by
  unfold IsUpperRule
  rw [markedMultiData_through]
  exact exists_isReadOn_through_iff Y h fun χ =>
    IsUpperMap (markedMultiData (markedThrough X Y) Δ) m f hjl P R χ

/-- **Changes of the lower circles are natural** for diffeomorphisms. -/
theorem isLowerRule_through_iff {hij : i ≠ j} {Q R : MarkedPath (markedThrough X Y)}
    {φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {ψ : (markedPoint M X j l '' S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M X i l '' S i l × f.levels →₀ ZMod 2)} (h : IsReadOn X φ ψ) :
    IsLowerRule hij m f S (markedThrough X Y) Δ Q R φ ↔ IsLowerRule (M := markedMulti M X) hij m f
      (fun a b => markedPoint M X a b '' S a b) Y (markedMultiData X Δ) Q R ψ := by
  unfold IsLowerRule
  rw [markedMultiData_through]
  exact exists_isReadOn_through_iff Y h fun χ =>
    IsLowerMap (markedMultiData (markedThrough X Y) Δ) m f hij Q R χ

end Rules

end FurtherProofs.FloerNaturality
