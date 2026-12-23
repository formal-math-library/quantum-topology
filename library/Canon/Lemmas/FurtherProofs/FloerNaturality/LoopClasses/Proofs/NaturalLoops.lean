/-
The action of parities commutes with changes of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.LoopHoms

/-!
# The action of parities is natural

The triangle maps with a top generator in a corner commute with the actions of parities on the
complexes of all paths over all marked surfaces.

## Main results

* `FurtherProofs.FloerNaturality.IsTopCorner.loopHom_comp`,
  `FurtherProofs.FloerNaturality.IsLowCorner.loopHom_comp`: the two corners.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N}

section Points

variable {a b : Fin N} {ι : Type*} {q : ι → M.Surface}

/-- Points that pair off do so on marked surfaces. -/
theorem PairOff.marked (h : PairOff M a b q) (Z : MarkedSurface M.Surface) :
    PairOff (markedMulti M Z) a b (Z.map ∘ q) := by
  obtain ⟨σ, hσ, hne, hq⟩ := h
  have e : ∀ i, (range ∘ (markedMulti M Z).curve i) =
      fun k => Z.map.toHomeomorph '' (range ∘ M.curve i) k :=
    fun i => funext fun k => range_comp Z.map (M.curve i k)
  refine ⟨σ, hσ, hne, fun c => ?_⟩
  rw [e, e, offCurves_image]
  exact (Z.map.toHomeomorph.image_connectedComponentIn
    (connectedComponentIn_nonempty_iff.1 ⟨_, hq c⟩)).le (mem_image_of_mem _ (hq c))

/-- Points off all circles are off the circles of marked surfaces. -/
theorem notMem_familySet_marked (hq : ∀ c, q c ∉ ⋃ e, familySet M.curve e)
    (Z : MarkedSurface M.Surface) (c : ι) :
    (Z.map ∘ q) c ∉ ⋃ e, familySet (markedMulti M Z).curve e := fun h => hq c <| by
  obtain ⟨e, he⟩ := mem_iUnion.1 h
  obtain ⟨k, t, ht⟩ := mem_iUnion.1 he
  exact mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨k, t, Z.map.injective ht⟩⟩

/-- A multi-diagram has points for every parity beside the circles of each family. -/
theorem exists_pairOff_hasParity (i : Fin N) (μ : (H1 M.Surface →ₗ[ℤ] ℤ) →+ ZMod 2) :
    ∃ (n : ℕ) (q : Fin n → M.Surface), Even n ∧ (∀ x, q x ∉ ⋃ e, familySet M.curve e) ∧
      (∀ j ≠ i, ∀ l ≠ i, PairOff M j l q) ∧
      ∀ j ≠ i, HasParity μ (M.curve i) (M.curve j) q ∧ HasParity μ (M.curve j) (M.curve i) q := by
  have := M.isOfType.compactSpace
  have := Fin.nontrivial_iff_two_le.2 M.two_le
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  exact exists_points_hasParity M.isCurveFamily_curve M.transverse hj₀ μ

end Points

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {f : Flavour} {i j l : Fin N} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {hk : M.k = 1} {Z : MarkedSurface M.Surface}

/-- The action of a parity commutes with the isomorphisms over one marked surface. -/
theorem loopHom_comp_pathIso {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k}
    {hk : D.k = 1} {hS : IsDiscSetting D f S} {Z : MarkedSurface D.Surface}
    (μ : (H1 D.Surface →ₗ[ℤ] ℤ) →+ ZMod 2) (r r' : PathDatum S Z) :
    loopHom μ m f hk hS r ≫ (pathIso m f hk hS r r').hom =
      (pathIso m f hk hS r r').hom ≫ loopHom μ m f hk hS r' :=
  pathLoop_comp_pathIso m f hk hS _ r r'

/-- The action of a parity commutes with the isomorphisms over different marked surfaces. -/
theorem loopHom_comp_transport {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k}
    {hk : D.k = 1} {X Y : MarkedSurface D.Surface} (μ : (H1 D.Surface →ₗ[ℤ] ℤ) →+ ZMod 2)
    (hS : IsClassClosed D S) (hord : HasDomainOrder D S) (r : PathDatum S X) (r' : PathDatum S Y) :
    loopHom μ m f hk (hord.isDiscSetting hS) r ≫ (transport m f hk hS hord r r').hom =
      (transport m f hk hS hord r r').hom ≫ loopHom μ m f hk (hord.isDiscSetting hS) r' :=
  pathLoop_comp_transport m f hk _ hS hord r r'

section Corner

variable {a b a' b' : Fin N} {hab : a ≠ b} {hab' : a' ≠ b'} {S : Set (M.Generator a b)}
  {S' : Set (M.Generator a' b')} {hS : IsDiscSetting (M.pair a b hab) f S}
  {hS' : IsDiscSetting (M.pair a' b' hab') f S'} {g : PathMaps hab hab' m f S S'}
  {V : ∀ Z : MarkedSurface M.Surface, MultiAnalyticData M → MarkedPath Z →
    MarkedPath Z → ((S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) → Prop}
  {μ : (H1 M.Surface →ₗ[ℤ] ℤ) →+ ZMod 2}

/-- The maps of a rule commute with the action of a parity when one of them does. -/
theorem IsRuleHom.loopHom_comp (hg : IsRuleHom m V hk hS hS' g)
    {r₀ : PathDatum (D := M.pair a b hab) S Z} {q₀ : PathDatum (D := M.pair a' b' hab') S' Z}
    (h : loopHom (D := M.pair a b hab) μ m f hk hS r₀ ≫ g Z r₀ q₀ =
      g Z r₀ q₀ ≫ loopHom (D := M.pair a' b' hab') μ m f hk hS' q₀)
    (r : PathDatum (D := M.pair a b hab) S Z) (q : PathDatum (D := M.pair a' b' hab') S' Z) :
    loopHom (D := M.pair a b hab) μ m f hk hS r ≫ g Z r q =
      g Z r q ≫ loopHom (D := M.pair a' b' hab') μ m f hk hS' q := by
  rw [← hg.conj_eq r r₀ q q₀]
  exact comp_comp_comm (loopHom_comp_pathIso (D := M.pair a b hab) μ r r₀)
    (comp_comp_comm h (loopHom_comp_pathIso (D := M.pair a' b' hab') μ q₀ q))

/-- The action of points on chains, read on a marked surface, determines the squares of classes. -/
theorem loopHom_comp_homMk {ι : Type*} [Fintype ι] {p : ι → M.Surface}
    (hp : ∀ x, p x ∉ ⋃ e, familySet M.curve e) (hcard : Even (Fintype.card ι))
    (hμ : HasParity μ (M.curve a) (M.curve b) p) (hμ' : HasParity μ (M.curve a') (M.curve b') p)
    {r : PathDatum (D := M.pair a b hab) S Z} {q : PathDatum (D := M.pair a' b' hab') S' Z} {φ h}
    {ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)} (hφ : IsReadOn Z φ ψ)
    (key : AreHomotopicAt (D := markedMulti M Z) m r.2.1 q.2.1
      (loopMap (D := markedMulti M Z) m f (markedPoint M Z a' b' '' S') (Z.map ∘ p) q.2.1 ∘ₗ ψ)
      (ψ ∘ₗ loopMap (D := markedMulti M Z) m f (markedPoint M Z a b '' S) (Z.map ∘ p) r.2.1)) :
    loopHom (D := M.pair a b hab) μ m f hk hS r ≫ VariableComplex.homMk
        (C := lowComplex (D := M.pair a b hab) m f S Z r.2.1)
        (C' := lowComplex (D := M.pair a' b' hab') m f S' Z q.2.1) φ h =
      VariableComplex.homMk (C := lowComplex (D := M.pair a b hab) m f S Z r.2.1)
        (C' := lowComplex (D := M.pair a' b' hab') m f S' Z q.2.1) φ h ≫
          loopHom (D := M.pair a' b' hab') μ m f hk hS' q := by
  have hoff : ∀ i j x, p x ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve j) := fun i j x =>
    FloerTheory.mem_offCurves_of_notMem (M.notMem_circle (hp x) i) (M.notMem_circle (hp x) j)
  rw [loopHom_eq_pathLoop (D := M.pair a b hab) m f hk hS r (hoff a b) hcard hμ,
    loopHom_eq_pathLoop (D := M.pair a' b' hab') m f hk hS' q (hoff a' b') hcard hμ']
  simp only [pathLoop, VariableComplex.homMk_comp]
  refine ((VariableComplex.homMk_eq_iff _ _).2 ?_).symm
  exact IsReadOn.areEquivariantlyHomotopic hab hab'
    (comp_comp_eq hφ (isReadOn_levelMap fun _ _ _ => rfl))
    (comp_comp_eq (isReadOn_levelMap fun _ _ _ => rfl) hφ) key

end Corner

/-- **Maps with a top generator at the second vertex** commute with the action of a parity. -/
theorem IsTopCorner.loopHom_comp {S : ∀ a b : Fin N, Set (M.Generator a b)}
    (H : IsTopCorner M m f S i hjl) {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
    (h₁ : S₁ = S i j) (h₃ : S₃ = S i l) {hS : IsDiscSetting (M.pair i j hij) f S₁}
    {hS' : IsDiscSetting (M.pair i l hil) f S₃} {g : PathMaps hij hil m f S₁ S₃}
    (hg : IsRuleHom m (IsTurnRule hjl m f S₁ S₃) hk hS hS' g)
    (μ : (H1 M.Surface →ₗ[ℤ] ℤ) →+ ZMod 2) (r : PathDatum (D := M.pair i j hij) S₁ Z)
    (q : PathDatum (D := M.pair i l hil) S₃ Z) :
    loopHom (D := M.pair i j hij) μ m f hk hS r ≫ g Z r q =
      g Z r q ≫ loopHom (D := M.pair i l hil) μ m f hk hS' q := by
  subst h₁ h₃
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨n, p, hn, hp, hpair, hμ⟩ := exists_pairOff_hasParity i μ
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := H.exists_eq hg hP hR
  refine hg.loopHom_comp (r₀ := ⟨_, lowPathOf (S i j) hP⟩) (q₀ := ⟨_, lowPathOf (S i l) hR⟩) ?_ r q
  rw [e]
  exact loopHom_comp_homMk hp ((Fintype.card_fin n).symm ▸ hn) (hμ j hij.symm).1 (hμ l hil.symm).1
    hφ (hψ.comp_loopMap (notMem_familySet_marked hp Z) (H.product Z) hP hR
      ((hpair j hij.symm l hil.symm).marked Z))

/-- **Maps with a top generator at the first vertex** commute with the action of a parity. -/
theorem IsLowCorner.loopHom_comp {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}
    (H : IsLowCorner M m f hij S₂ S₃) {hS : IsDiscSetting (M.pair j l hjl) f S₂}
    {hS' : IsDiscSetting (M.pair i l hil) f S₃} {g : PathMaps hjl hil m f S₂ S₃}
    (hg : IsRuleHom m (IsLowTurnRule hij m f S₂ S₃) hk hS hS' g)
    (μ : (H1 M.Surface →ₗ[ℤ] ℤ) →+ ZMod 2) (r : PathDatum (D := M.pair j l hjl) S₂ Z)
    (q : PathDatum (D := M.pair i l hil) S₃ Z) :
    loopHom (D := M.pair j l hjl) μ m f hk hS r ≫ g Z r q =
      g Z r q ≫ loopHom (D := M.pair i l hil) μ m f hk hS' q := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨n, p, hn, hp, hpair, hμ⟩ := exists_pairOff_hasParity l μ
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := H.exists_eq hg hQ hR
  refine hg.loopHom_comp (r₀ := ⟨_, lowPathOf S₂ hQ⟩) (q₀ := ⟨_, lowPathOf S₃ hR⟩) ?_ r q
  rw [e]
  exact loopHom_comp_homMk hp ((Fintype.card_fin n).symm ▸ hn) (hμ j hjl).2 (hμ i hil).2 hφ
    (hψ.comp_loopMap (notMem_familySet_marked hp Z) (H.product Z) hQ hR
      ((hpair i hil j hjl).marked Z))

end FurtherProofs.FloerNaturality
