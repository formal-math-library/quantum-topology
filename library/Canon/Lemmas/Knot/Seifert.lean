/-
First properties of Seifert surfaces and of the genus of a knot.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Surface.TypeCompact

/-!
# First properties of Seifert surfaces and of the genus

Lemmas on `Knot.IsSeifertSurface` and `Knot.genus`: a Seifert surface contains its knot, is
compact, connected, nonempty and, in a Hausdorff ambient manifold, closed; the genus of a knot is at most
the genus of each of its Seifert surfaces and is the genus of one of them.
-/

open Set
open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {F : Set M} {g : ℕ}

/-- A point of the boundary curve `C`, at which `F` is a surface with boundary curve `C`, is a
point of `F`. -/
theorem IsSurfaceWithEdgeAt.mem {F C : Set M} {p : M} (h : IsSurfaceWithEdgeAt F C p)
    (hp : p ∈ C) : p ∈ F := by
  obtain ⟨φ, -, hpφ, hF, hC⟩ := h
  have h1 : φ p ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
    hC ▸ mem_image_of_mem φ ⟨hpφ, hp⟩
  have h2 : φ p ∈ φ '' (φ.source ∩ F) := by
    rw [hF]
    exact ⟨h1.1, h1.2.1, le_of_eq h1.2.2.symm⟩
  obtain ⟨x, ⟨hx, hxF⟩, hxp⟩ := h2
  rwa [← φ.injOn hx hpφ hxp]

/-- A knot has a point. -/
theorem carrier_nonempty (K : Link (𝓡 3) M 1) : K.carrier.Nonempty :=
  ⟨K 0 0, mem_iUnion.mpr ⟨0, mem_range_self 0⟩⟩

/-- A set which is a connected orientable surface of genus `g` with one boundary circle and no
puncture, a smooth surface near each of its points off the knot `K`, and a smooth surface with
boundary curve `K` near each point of `K`, is a Seifert surface of `K`. -/
theorem IsSeifertSurface.of_isOfType (h1 : Surface.IsOfType F g 1 0)
    (h2 : ∀ p ∈ F \ K.carrier, IsSurfaceAt F p)
    (h3 : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) : IsSeifertSurface K F :=
  ⟨⟨g, h1⟩, h2, h3⟩

/-- A Seifert surface is a connected orientable surface of some genus with one boundary circle
and no puncture. -/
theorem IsSeifertSurface.exists_isOfType (h : IsSeifertSurface K F) :
    ∃ g : ℕ, Surface.IsOfType F g 1 0 :=
  h.1

/-- A Seifert surface of a knot contains the knot. -/
theorem IsSeifertSurface.carrier_subset (h : IsSeifertSurface K F) : K.carrier ⊆ F :=
  fun p hp => (h.2.2 p hp).mem hp

/-- A Seifert surface is not empty. -/
theorem IsSeifertSurface.nonempty (h : IsSeifertSurface K F) : F.Nonempty :=
  (carrier_nonempty K).mono h.carrier_subset

/-- A Seifert surface is compact. -/
theorem IsSeifertSurface.isCompact (h : IsSeifertSurface K F) : IsCompact F := by
  obtain ⟨g, hg⟩ := h.1
  exact isCompact_iff_compactSpace.mpr hg.compactSpace

/-- A Seifert surface is connected. -/
theorem IsSeifertSurface.isConnected (h : IsSeifertSurface K F) : IsConnected F := by
  obtain ⟨g, hg⟩ := h.1
  exact isConnected_iff_connectedSpace.mpr hg.connectedSpace

/-- In a Hausdorff manifold a Seifert surface is a closed set. -/
theorem IsSeifertSurface.isClosed [T2Space M] (h : IsSeifertSurface K F) : IsClosed F :=
  h.isCompact.isClosed

/-- The ambient manifold is not a Seifert surface of a knot when it is not compact. -/
theorem not_isSeifertSurface_univ [NoncompactSpace M] : ¬ IsSeifertSurface K (univ : Set M) :=
  fun h => noncompact_univ M h.isCompact

/-- The empty set is not a Seifert surface. -/
theorem not_isSeifertSurface_empty : ¬ IsSeifertSurface K (∅ : Set M) :=
  fun h => h.nonempty.ne_empty rfl

/-- The genus of a knot is at most the genus of each of its Seifert surfaces. -/
theorem genus_le (h : IsSeifertSurface K F) (hg : Surface.IsOfType F g 1 0) : genus K ≤ g :=
  Nat.sInf_le ⟨F, h, hg⟩

/-- A knot with a Seifert surface has a Seifert surface whose genus is the genus of the knot. -/
theorem exists_isSeifertSurface_genus (h : IsSeifertSurface K F) :
    ∃ F' : Set M, IsSeifertSurface K F' ∧ Surface.IsOfType F' (genus K) 1 0 := by
  obtain ⟨g, hg⟩ := h.1
  exact Nat.sInf_mem
    (s := {g | ∃ F : Set M, IsSeifertSurface K F ∧ Surface.IsOfType F g 1 0}) ⟨g, F, h, hg⟩

/-- A number which is at most the genus of every Seifert surface of a knot with a Seifert
surface is at most the genus of the knot. -/
theorem le_genus {g₀ : ℕ} (h : IsSeifertSurface K F)
    (h₀ : ∀ (F' : Set M) (g' : ℕ), IsSeifertSurface K F' → Surface.IsOfType F' g' 1 0 → g₀ ≤ g') :
    g₀ ≤ genus K := by
  obtain ⟨F', hF', hg'⟩ := exists_isSeifertSurface_genus h
  exact h₀ F' _ hF' hg'

/-- A knot with a Seifert surface of genus zero has genus zero. -/
theorem genus_eq_zero_of_isSeifertSurface (h : IsSeifertSurface K F)
    (hg : Surface.IsOfType F 0 1 0) : genus K = 0 :=
  Nat.le_zero.mp (genus_le h hg)

/-- The genus of a knot with a Seifert surface is `g₀` exactly when the knot has a Seifert
surface of genus `g₀` and none of smaller genus. -/
theorem genus_eq_iff {g₀ : ℕ} (h : IsSeifertSurface K F) :
    genus K = g₀ ↔ (∃ F' : Set M, IsSeifertSurface K F' ∧ Surface.IsOfType F' g₀ 1 0) ∧
      ∀ (F' : Set M) (g' : ℕ), IsSeifertSurface K F' → Surface.IsOfType F' g' 1 0 → g₀ ≤ g' := by
  constructor
  · rintro rfl
    exact ⟨exists_isSeifertSurface_genus h, fun F' g' h' hg' => genus_le h' hg'⟩
  · rintro ⟨⟨F', hF', hg'⟩, hmin⟩
    exact le_antisymm (genus_le hF' hg') (le_genus h hmin)

/-- By convention the genus of a knot without any Seifert surface is zero. -/
theorem genus_eq_zero_of_forall_not (h : ∀ F : Set M, ¬ IsSeifertSurface K F) :
    genus K = 0 := by
  have : {g | ∃ F : Set M, IsSeifertSurface K F ∧ Surface.IsOfType F g 1 0} = ∅ :=
    eq_empty_of_forall_notMem fun g ⟨F, hF, _⟩ => h F hF
  rw [genus, this, Nat.sInf_empty]

/-- The genus of a knot is positive exactly when the knot has a Seifert surface and bounds no
disc, that is, has no Seifert surface of genus zero. -/
theorem one_le_genus_iff :
    1 ≤ genus K ↔ (∃ F : Set M, IsSeifertSurface K F) ∧
      ¬ ∃ F : Set M, IsSeifertSurface K F ∧ Surface.IsOfType F 0 1 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hno
      rw [genus_eq_zero_of_forall_not fun F hF => hno ⟨F, hF⟩] at h
      exact Nat.not_succ_le_zero 0 h
    · rintro ⟨F, hF, h0⟩
      rw [genus_eq_zero_of_isSeifertSurface hF h0] at h
      exact Nat.not_succ_le_zero 0 h
  · rintro ⟨⟨F, hF⟩, hno⟩
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    obtain ⟨F', hF', hg'⟩ := exists_isSeifertSurface_genus hF
    exact hno ⟨F', hF', h0 ▸ hg'⟩

/-- The genus of a knot is zero exactly when the knot bounds a disc or has no Seifert surface
at all. -/
theorem genus_eq_zero_iff :
    genus K = 0 ↔ (∃ F : Set M, IsSeifertSurface K F ∧ Surface.IsOfType F 0 1 0) ∨
      ∀ F : Set M, ¬ IsSeifertSurface K F := by
  constructor
  · intro h0
    by_cases hex : ∃ F : Set M, IsSeifertSurface K F
    · obtain ⟨F, hF⟩ := hex
      obtain ⟨F', hF', hg'⟩ := exists_isSeifertSurface_genus hF
      exact Or.inl ⟨F', hF', h0 ▸ hg'⟩
    · exact Or.inr fun F hF => hex ⟨F, hF⟩
  · rintro (⟨F, hF, h0⟩ | hno)
    · exact genus_eq_zero_of_isSeifertSurface hF h0
    · exact genus_eq_zero_of_forall_not hno

end Knot
