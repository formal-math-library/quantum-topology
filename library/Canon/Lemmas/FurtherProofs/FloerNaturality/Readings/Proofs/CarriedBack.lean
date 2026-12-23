/-
Data and maps of changes of circles, read back along a carried multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.ReorderedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedMulti

/-!
# Carried multi-diagrams, read back

A diffeomorphism of surfaces that carries the circles of the multi-diagram `M` to those of `M₁`
makes the surface of `M₁` a marked surface of `M`.  Data of `M₁` are data of `M` there: with them
both multi-diagrams have the same paths, regular paths, numbers of discs, antichains of domains and
maps of changes of circles.

## Main definitions

* `FurtherProofs.FloerNaturality.IsReadAs`: the data of both multi-diagrams agree.

## Main results

* `FurtherProofs.FloerNaturality.IsCarriedMulti.exists_isReadAs`: such data exist.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N N₁ : ℕ} {M : MultiDiagram N} {M₁ : MultiDiagram N₁} {ι : Fin N → Fin N₁}

/-- Maps that are read on a marked surface, and from there by other bijections. -/
theorem IsReadOn.comp_relabel {Z : MarkedSurface M.Surface} {a b a' b' : Fin N} {f : Flavour}
    {S : Set (M.Generator a b)} {S' : Set (M.Generator a' b')}
    {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    {ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)} (h : IsReadOn Z φ ψ) {T T' : Type}
    {χ : (T × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T' × f.levels →₀ ZMod 2)} {e : S ≃ T} {e' : S' ≃ T'}
    (hχ : χ ∘ₗ relabel (ZMod 2) f.levels (((markedPoint M Z a b).image S).symm.trans e) =
      relabel (ZMod 2) f.levels (((markedPoint M Z a' b').image S').symm.trans e') ∘ₗ ψ) :
    χ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ := by
  have hrel : ∀ {A B C : Type} (u : A ≃ B) (v : A ≃ C), relabel (ZMod 2) f.levels v =
      relabel (ZMod 2) f.levels (u.symm.trans v) ∘ₗ relabel (ZMod 2) f.levels u := fun u v => by
    rw [relabel, relabel, relabel, ← Finsupp.lmapDomain_comp, Prod.map_comp_map, Equiv.coe_trans,
      comp_assoc, Equiv.symm_comp_self, comp_id, comp_id]
  rw [hrel ((markedPoint M Z a b).image S) e, hrel ((markedPoint M Z a' b').image S') e',
    ← LinearMap.comp_assoc, hχ, LinearMap.comp_assoc, h, LinearMap.comp_assoc]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- On the surface of `M₁`, marked by `Φ`, the multi-diagram `M` with the data `Δ` is `M₁` with the
data `Δ₁`, where `e` reads the generators. -/
structure IsReadAs (ι : Fin N → Fin N₁) (Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M₁.Surface)
    (hΦ : IsOrientationPreservingOn Φ univ) (hd : M₁.d = M.d) (Δ : MultiAnalyticData M)
    (Δ₁ : MultiAnalyticData M₁) (e : ∀ i j, M.Generator i j ≃ M₁.Generator (ι i) (ι j)) :
    Prop where
  /-- The generators are carried by the diffeomorphism. -/
  carries i j x : Carries Φ x.1 (e i j x).1
  /-- The paths of the data. -/
  isPath_iff {i j : Fin N} (hij : i ≠ j) (hij' : ι i ≠ ι j) (P : M₁.PathOn) :
    ((markedMultiData ⟨M₁.Surface, Φ, hΦ⟩ Δ).pairData i j hij).IsPath
      (castPath (S := M₁.Surface) hd P) ↔ (Δ₁.pairData (ι i) (ι j) hij').IsPath P
  /-- The regular paths. -/
  isRegularPath_iff {i j : Fin N} (hij : i ≠ j) (hij' : ι i ≠ ι j) (P : M₁.PathOn) :
    (markedMultiData ⟨M₁.Surface, Φ, hΦ⟩ Δ).IsRegularPath 3 i j hij
      (castPath (S := M₁.Surface) hd P) ↔ Δ₁.IsRegularPath 3 (ι i) (ι j) hij' P
  /-- The numbers of discs. -/
  discs_eq {i j : Fin N} (hij : i ≠ j) (m : Fin M.k) (m₁ : Fin M₁.k) (S : Set (M.Generator i j))
    (P : M₁.PathOn) (x y : S) (n : ℤ) : discs m₁ P (e i j x) (e i j y) n =
      markedCount (D := M.pair i j hij) m S ⟨M₁.Surface, Φ, hΦ⟩ (castPath (S := M₁.Surface) hd P) x
        y n
  /-- The torsion generators. -/
  image_torsionGenerators (m : Fin M.k) (m₁ : Fin M₁.k) {i j : Fin N} (hij : i ≠ j) :
    e i j '' torsionGenerators M m i j = torsionGenerators M₁ m₁ (ι i) (ι j)
  /-- The antichains of domains. -/
  isProductSetting {i j l : Fin N} {m : Fin M.k} (m₁ : Fin M₁.k) {f₁ f₂ f : Flavour}
    {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}
    (H : IsProductSetting (markedMulti M ⟨M₁.Surface, Φ, hΦ⟩) m f₁ f₂ f (markedPoint M _ i j '' S₁)
      (markedPoint M _ j l '' S₂) (markedPoint M _ i l '' S₃)) :
    IsProductSetting M₁ m₁ f₁ f₂ f (e i j '' S₁) (e j l '' S₂) (e i l '' S₃)
  /-- The maps of changes of the upper circles. -/
  exists_isUpperMap {i j l : Fin N} (hij : i ≠ j) {hjl : j ≠ l} (hjl' : ι j ≠ ι l) {m : Fin M.k}
    (m₁ : Fin M₁.k) {f : Flavour} {S : ∀ a b : Fin N, Set (M.Generator a b)} {P R : M₁.PathOn}
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperRule hjl m f S ⟨M₁.Surface, Φ, hΦ⟩ Δ (castPath (S := M₁.Surface) hd P)
      (castPath (S := M₁.Surface) hd R) φ) :
    ∃ ψ, IsUpperMap Δ₁ m₁ f hjl' P R ψ ∧ ψ ∘ₗ relabel (ZMod 2) f.levels ((e i j).image (S i j)) =
      relabel (ZMod 2) f.levels ((e i l).image (S i l)) ∘ₗ φ
  /-- The maps of changes of the lower circles. -/
  exists_isLowerMap {i j l : Fin N} {hij : i ≠ j} (hij' : ι i ≠ ι j) (hjl : j ≠ l) {m : Fin M.k}
    (m₁ : Fin M₁.k) {f : Flavour} {S : ∀ a b : Fin N, Set (M.Generator a b)} {Q R : M₁.PathOn}
    {φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsLowerRule hij m f S ⟨M₁.Surface, Φ, hΦ⟩ Δ (castPath (S := M₁.Surface) hd Q)
      (castPath (S := M₁.Surface) hd R) φ) :
    ∃ ψ, IsLowerMap Δ₁ m₁ f hij' Q R ψ ∧ ψ ∘ₗ relabel (ZMod 2) f.levels ((e j l).image (S j l)) =
      relabel (ZMod 2) f.levels ((e i l).image (S i l)) ∘ₗ φ

/-- **Data of a carried multi-diagram are read back.** -/
theorem IsCarriedMulti.exists_isReadAs {Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M₁.Surface}
    (hΦ : IsOrientationPreservingOn Φ univ) (h : IsCarriedMulti M M₁ ι Φ) (hι : Injective ι)
    (Δ₁ : MultiAnalyticData M₁) : ∃ Δ e, IsReadAs ι Φ hΦ h.d_eq Δ Δ₁ e := by
  have hd := h.d_eq
  obtain ⟨two, g, k, d, hdk, hd', S₁, hS₁, curve, w, hemb, hdisj, htr, htri, hw, hw', hcomp⟩ := M₁
  obtain rfl : d = M.d := hd
  obtain rfl : g = M.genus := h.genus
  obtain rfl : k = M.k := h.one'.trans h.one.symm
  change M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁ at Φ
  obtain rfl : w = Φ ∘ M.w := funext fun m => (h.w m m).symm
  let Z : MarkedSurface M.Surface := ⟨S₁, Φ, hΦ⟩
  let M₁ : MultiDiagram N₁ := ⟨two, M.genus, M.k, M.d, hdk, hd', S₁, hS₁, curve, Φ ∘ M.w, hemb,
    hdisj, htr, htri, hw, hw', hcomp⟩
  have hc : AreFamilies (M₁.pair _ _ (zero_ne_one_index M₁)) (markedMulti M Z).curve :=
    ⟨M.two_le, fun i => ⟨(markedMulti M Z).curve_isSmoothEmbedding i,
      (markedMulti M Z).curve_disjoint i, fun m => (markedMulti M Z).w_notMem m i,
      (markedMulti M Z).component i⟩, (markedMulti M Z).transverse,
      fun _ _ _ => circleSet_inter_eq_empty (markedMulti M Z)⟩
  have hperm : ∀ i, ∃ π : Equiv.Perm (Fin M.d), ∀ k,
      range ((markedMulti M Z).curve i k) = range (M₁.curve (ι i) (π k)) := fun i =>
    IsConjugateDiagram.exists_equiv_of_range_eq (M₁.curve_disjoint (ι i))
      ((markedMulti M Z).curve_disjoint i) (fun _ => range_nonempty _) (fun _ => range_nonempty _)
      (h.curve i)
  choose π hπ using hperm
  obtain ⟨Δ, hΔ⟩ := exists_markedMultiData_eq Z (hc.reorderedData h.surjective hπ Δ₁)
  have : Subsingleton (Fin M.k) := by rw [h.one]; infer_instance
  have hE : ∀ {i j} (S : Set (M.Generator i j)) (x : markedPoint M Z i j '' S),
      hc.reorderedPoint hπ i j ((((markedPoint M Z i j).image S).symm.trans
        (((markedPoint M Z i j).trans (hc.reorderedPoint hπ i j).symm).image S)) x).1 = x :=
    fun {i j} S x => ((hc.reorderedPoint hπ i j).apply_symm_apply _).trans
      ((markedPoint M Z i j).apply_symm_apply _)
  have hS : ∀ {i j} (S : Set (M.Generator i j)),
      hc.reorderedPoint hπ i j ⁻¹' (markedPoint M Z i j '' S) =
        ((markedPoint M Z i j).trans (hc.reorderedPoint hπ i j).symm) '' S := fun S =>
    ((image_comp _ _ S).trans (Equiv.image_symm_eq_preimage _ _)).symm
  refine ⟨Δ, fun i j => (markedPoint M Z i j).trans (hc.reorderedPoint hπ i j).symm, ?_⟩
  constructor
  case carries =>
    intro i j x
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
    exact ⟨p, Equiv.refl _, hp, (symmetricMap_mk Φ p).symm.trans (congrArg _ hp)⟩
  case isPath_iff =>
    intro i j hij hij' P
    rw [hΔ]
    rfl
  case isRegularPath_iff =>
    intro i j hij hij' P
    rw [hΔ]
    exact ⟨hc.isRegularPath_of_reorderedData hπ h.surjective hij',
      hc.isRegularPath_reorderedData h.surjective hπ⟩
  case discs_eq =>
    intro i j hij m m₁ S P x y n
    obtain rfl : m = m₁ := Subsingleton.elim _ _
    have := hc.discs_reorderedPoint (m := m) hπ P ((hc.reorderedPoint hπ i j).symm
      (markedPoint M Z i j x)) ((hc.reorderedPoint hπ i j).symm (markedPoint M Z i j y)) n
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  case image_torsionGenerators =>
    intro m m₁ i j hij
    obtain rfl : m = m₁ := Subsingleton.elim _ _
    refine (hS _).symm.trans (Eq.trans ?_ (hc.preimage_torsionGenerators hπ m i j))
    exact congrArg _ (image_markedPoint_torsionGenerators m hij Z)
  case isProductSetting =>
    intro i j l m m₁ f₁ f₂ f S₁ S₂ S₃ H
    obtain rfl : m = m₁ := Subsingleton.elim _ _
    have := hc.isProductSetting_of_multi hπ ⟨hι, h.surjective⟩ H
    rwa [hS, hS, hS] at this
  case exists_isUpperMap =>
    rintro i j l hij hjl hjl' m m₁ f S P R φ ⟨ψ₀, hψ₀, hread⟩
    obtain rfl : m = m₁ := Subsingleton.elim _ _
    rw [hΔ] at hψ₀
    obtain ⟨ψ, hψ, e⟩ := hc.exists_isUpperMap hπ h.surjective hij (hι.ne hij) hjl hjl' _
      (hE (S i l)) _ (hE (S i j)) hψ₀
    exact ⟨ψ, hψ, hread.comp_relabel e⟩
  case exists_isLowerMap =>
    rintro i j l hij hij' hjl m m₁ f S Q R φ ⟨ψ₀, hψ₀, hread⟩
    obtain rfl : m = m₁ := Subsingleton.elim _ _
    rw [hΔ] at hψ₀
    obtain ⟨ψ, hψ, e⟩ := hc.exists_isLowerMap hπ h.surjective hij hij' hjl (hι.ne hjl) _
      (hE (S i l)) _ (hE (S j l)) hψ₀
    exact ⟨ψ, hψ, hread.comp_relabel e⟩

end FurtherProofs.FloerNaturality
