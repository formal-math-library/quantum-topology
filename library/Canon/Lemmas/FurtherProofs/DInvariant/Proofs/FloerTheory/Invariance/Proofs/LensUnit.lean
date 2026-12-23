import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.LoopGuard
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Finger.Proofs.Bigon

/-!
# The lens of a finger beside a guard of loops

On a diagram with one basepoint and a guard of loops off a polygon, a class of multiplicity zero
at the basepoint with a disc has non-negative values at the guard, so with the ends and the index
of the polygon it has its domain.  Hence near the complex structure the signed count of the discs
of multiplicity zero between the ends of the polygon is a unit at regular paths, for systems of
orientations on any set with the paths of the data.  This applies to the lens of a finger, where
the diagram need only be admissible for one `Spinᶜ` structure (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Sections 7 and 8).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.eventually_isUnit_weightCount_zero`: one polygon.
* `FurtherProofs.DInvariant.FloerTheory.exists_lens_isUnit_weightCount_zero`: the lens of a finger.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

open FloerAnalysis.Isotopy (IsBand)

open FarFloer.Signs (IsGraphLens openGraphLens)

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

open FurtherProofs.DInvariant

variable {D : PointedDiagram} (A : AnalyticData D) [Fact (1 ≤ (3 : ℝ≥0∞))] {W Q : Set D.Surface}
  {G : Set D.Generator} (hG : HasLoopGuard D W Q G)
  (hQ : Q ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hW : W ⊆ range D.w) (hk : D.k = 1)
  (m : Fin D.k)

include hG hQ hW hk in
/-- **One polygon off a guard of loops counts a unit of multiplicity zero** near the complex
structure, at regular paths and for every system of orientations. -/
theorem eventually_isUnit_weightCount_zero {x y : D.Generator} (hx : x ∈ G)
    {φ : Cls D.lower D.upper x y} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hfw : ∀ i, f (D.w i) = 0)
    (hfQ : ∀ v ∈ Q, f v = 0) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hflat : Cells.HasNoFlatDomainsBelow D f)
    (hpoly : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      D.IsMinusRegular 3 K → ∀ 𝒥, (∀ P, A.IsPath P → P ∈ 𝒥) →
        ∀ o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
          IsUnit (DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
            (fun a b (t : Disc D.lower D.upper K a b) =>
              o.diskSign (x := a) (y := b) K t.1.1 t.2.1) (D.w m) x y 0) := by
  classical
  filter_upwards [FarFloer.SuturedNotTaut.eventually_ncard_eq_one_of_below A hf hfw hμ hflat hpoly,
    eventually_mem_nhdsWithin] with K hone hK hreg 𝒥 h𝒥 o
  obtain ⟨O₀, hO₀⟩ := Set.ncard_eq_one.1 hone
  obtain ⟨ψ₀, hψ₀, hmem⟩ := mem_iUnion₂.1 (hO₀.ge (mem_singleton O₀))
  -- the class of the one orbit has index one and multiplicity zero
  have hind : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ₀ 1 := by
    obtain ⟨ν, hν, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ₀).1
    have h1 := (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ₀).2.2 ν f hν hψ₀
    have h2 := (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).2.2 1 f hμ hf
    exact (Int.cast_injective (h1.trans h2.symm) : ν = 1) ▸ hν
  have hmult : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) ψ₀ 0 :=
    (hψ₀ _ (D.w_notMem m) 0).2 (hfw m).symm
  let t₀ : Disc D.lower D.upper K x y := ⟨⟨ψ₀, hind⟩, O₀, hmem⟩
  have huniq : ∀ t : DiscLevels.Counted (fun a b (t : Disc D.lower D.upper K a b) => t.1.1)
      (D.w m) x y 0,
      (t : Disc D.lower D.upper K x y) = t₀ := by
    rintro ⟨⟨⟨ψ, hψμ⟩, O, hO⟩, hn⟩
    obtain ⟨g, -, hg, -⟩ := BP.exists_hasClass ψ
    have hgw : ∀ v ∈ W, f v = g v := fun v hv => by
      obtain ⟨i, rfl⟩ := hW hv
      obtain rfl : i = m := have := Fin.subsingleton_iff_le_one.2 hk.le; Subsingleton.elim _ _
      rw [hfw, (hg _ (D.w_notMem i) 0).1 hn]
    have hgQ : ∀ v ∈ Q, f v ≤ g v := fun v hv => by
      obtain ⟨u, hu, -⟩ := id hO
      rw [hfQ v hv]
      exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hK hu (hQ hv)
        ((hg _ (hQ hv) _).2 rfl)
    have heq := hG.eq_of_le hx hμ hψμ hf hg hgw hgQ
    obtain rfl : O = O₀ := hO₀.le (mem_iUnion₂.2 ⟨ψ, fun v hv n => (hg v hv n).trans
      (by rw [heq v hv]), hO⟩)
    obtain rfl : ψ = ψ₀ := eq_of_mem_unparametrizedModuli hO hmem
    rfl
  have : Unique (DiscLevels.Counted (fun a b (t : Disc D.lower D.upper K a b) => t.1.1)
      (D.w m) x y 0 :
      Type _) := ⟨⟨⟨t₀, hmult⟩⟩, fun t => Subtype.ext (huniq t)⟩
  unfold DiscLevels.weightCount
  rw [finsum_unique, huniq]
  exact Int.isUnit_iff.2 <| FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc A (by norm_num)
    ENNReal.ofNat_ne_top h𝒥 o hK hind
    (fun u hu => hreg x y ψ₀ u hu <| by
      obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses x.2 hind one_ne_zero hu.2.choose hu.2.choose_spec.1
      by_contra! hne
      exact hz (by rw [hne z, hne z'])) hmem

include hG hQ hW hk in
/-- **The lens of a finger off a guard of loops counts a unit of multiplicity zero.**  One of its
corners starts it: any two generators that differ only there, the first at that corner, have a
class of index one with domain zero off the lens, and near the complex structure the count is a
unit when the first is in the guarded set. -/
theorem exists_lens_isUnit_weightCount_zero {g : ℝ × ℝ → D.Surface} {q f : ℝ → ℝ}
    {lo a b hi ρ : ℝ} (L : IsGraphLens q f lo a b hi ρ) (hg : IsBand g)
    (hlow : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ → (g (u, v) ∈ Manifold3.circleSet D.lower ↔ v = q u))
    (hupp : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ → (g (u, v) ∈ Manifold3.circleSet D.upper ↔ v = f u))
    (hw : ∀ i, D.w i ∉ g '' openGraphLens q f a b)
    (hlQ : ∀ v ∈ Q, v ∉ g '' openGraphLens q f a b) :
    ∃ p p' : D.Surface, p ≠ p' ∧ ({p, p'} : Set D.Surface) = {g (a, q a), g (b, q b)} ∧
      (∀ (x y : D.Generator) (R : Multiset D.Surface),
        SymmetricProductSpace.points x.1 = p ::ₘ R → SymmetricProductSpace.points y.1 = p' ::ₘ R →
        ∃ (φ : Cls D.lower D.upper x y) (F : D.Surface → ℤ),
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F ∧
          ∀ v ∉ g '' openGraphLens q f a b, F v = 0) ∧
      ∀ A : AnalyticData D, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        D.IsMinusRegular 3 K → ∀ 𝒥, (∀ P, A.IsPath P → P ∈ 𝒥) →
          ∀ (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
            (x y : D.Generator) (R : Multiset D.Surface), x ∈ G →
            SymmetricProductSpace.points x.1 = p ::ₘ R →
            SymmetricProductSpace.points y.1 = p' ::ₘ R →
            IsUnit (DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
              (fun a b (t : Disc D.lower D.upper K a b) =>
                o.diskSign (x := a) (y := b) K t.1.1 t.2.1) (D.w m) x y 0) := by
  obtain ⟨p, p', hne, hpair, -, hflat, hclass⟩ := L.exists_bigon hg hlow hupp
  refine ⟨p, p', hne, hpair, fun x y R hxR hyR => ?_, fun A => ?_⟩
  · obtain ⟨⟨ψ, hψ, hμ⟩, -⟩ := hclass x y R hxR hyR
    exact ⟨ψ, _, hμ, hψ, fun v hv => indicator_of_notMem hv _⟩
  have := D.finite_generator
  have hev : ∀ x y : D.Generator, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      (x ∈ G ∧ ∃ R, SymmetricProductSpace.points x.1 = p ::ₘ R ∧
          SymmetricProductSpace.points y.1 = p' ::ₘ R) →
      D.IsMinusRegular 3 K → ∀ 𝒥, (∀ P, A.IsPath P → P ∈ 𝒥) →
        ∀ o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
          IsUnit (DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
            (fun a b (t : Disc D.lower D.upper K a b) =>
              o.diskSign (x := a) (y := b) K t.1.1 t.2.1) (D.w m) x y 0) := fun x y => by
    by_cases h : x ∈ G ∧ ∃ R, SymmetricProductSpace.points x.1 = p ::ₘ R ∧
        SymmetricProductSpace.points y.1 = p' ::ₘ R
    · obtain ⟨hx, R, hxR, hyR⟩ := h
      obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := hclass x y R hxR hyR
      filter_upwards [eventually_isUnit_weightCount_zero A hG hQ hW hk m hx hψ
        (fun i => indicator_of_notMem (hw i) _) (fun v hv => indicator_of_notMem (hlQ v hv) _)
        hμ hflat (Or.inl hpoly)] with K hK _ using hK
    · exact Eventually.of_forall fun K h' => absurd h' h
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (hev x)]
    with K hK hreg 𝒥 h𝒥 o x y R hx hxR hyR
  exact hK x y ⟨hx, R, hxR, hyR⟩ hreg 𝒥 h𝒥 o

end FurtherProofs.DInvariant.FloerTheory

end
