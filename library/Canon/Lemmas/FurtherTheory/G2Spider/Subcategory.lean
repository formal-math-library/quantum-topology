/-
The single strands form a full subcategory of all G2 webs.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Expansion
import Canon.Lemmas.FurtherTheory.G2Spider.Retraction
import Canon.Lemmas.Skein.Spider.G2.DoubleEdgeNonzero

/-!
# Single strands as a full subcategory of all G2 webs

* `FurtherTheory.G2Spider.inclusion`: the functor from the spider on single strands to the
  category of webs of both strand types modulo the printed relations.
* `FurtherTheory.G2Spider.spiderInclusion`: the functor from there on to the G2 spider, which gives
  the two smallest faces with double legs their values.
* `FurtherTheory.G2Spider.inclusion_full`, `FurtherTheory.G2Spider.Inverses.inclusion_faithful`:
  it is full where the denominators of the expansion of a double edge are units, and faithful
  where `q + 2 + q⁻¹` is a unit as well.
* `FurtherTheory.G2Spider.Inverses.spiderInclusion_faithful`: so is the functor to the G2 spider.
* `FurtherTheory.G2Spider.exists_inverses`: the units, when `v` is not a root of unity.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The morphism of all webs given by a morphism of webs of single strands. -/
def includeHom (s t : List singleSignature.Colour) :
    WebHom (singleRelations v) s t →
      WebHom (relations v) (singleWord s) (singleWord t) :=
  fun f => Quotient.liftOn' f
    (fun m => Hom₂.mk (allRelations (relations v)) (embedSingle m.1) (embedSingle_mem m.2))
    fun m m' h => Hom₂.mk_eq_mk_iff.2 <| by
      rw [← map_sub]
      have h' := (Submodule.quotientRel_def _).1 h
      exact embedSingle_mem_relSpan h'

/-- The inclusion of webs of single strands into webs of both strand types modulo the printed
relations. -/
def inclusion : Spider v ⥤ PlanarWebCategory signature (relations v) where
  obj s := ⟨singleWord s.word⟩
  map {s t} f := includeHom v s.word t.word f
  map_id s := Hom₂.mk_congr (map_one _)
  map_comp {s t u} f g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    exact Hom₂.mk_congr (map_mul _ _ _)

/-- The inclusion of webs of single strands into the G2 spider. -/
abbrev spiderInclusion : Spider v ⥤ G2.Spider v :=
  inclusion v ⋙ toSpider v

/-- Where the denominators of the expansion of a double edge are units, the inclusion is full. -/
theorem inclusion_full {a b : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) : (inclusion v).Full where
  map_surjective {s t} f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨g, hg, e⟩ := exists_embedSingle_eq ha hb hm
    exact ⟨homMk g hg, (Hom₂.mk_eq_mk_iff.2 e.sub_mem).symm⟩

variable {v}

/-- Where `q + 2 + q⁻¹` is a unit as well, the inclusion into the G2 spider is faithful. -/
theorem Inverses.spiderInclusion_faithful {a b k : K} (h : Inverses v a b k) :
    (spiderInclusion v).Faithful where
  map_injective {s t f g} e := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    refine Hom₂.mk_eq_mk_iff.2 (h.relSpan_of_embedSingle ?_)
    rw [map_sub]
    exact Hom₂.mk_eq_mk_iff.1 e

/-- Where `q + 2 + q⁻¹` is a unit as well, the inclusion is faithful. -/
theorem Inverses.inclusion_faithful {a b k : K} (h : Inverses v a b k) :
    (inclusion v).Faithful :=
  have := h.spiderInclusion_faithful
  .of_comp (inclusion v) (toSpider v)

/-- The closed expansion of a double edge is `q + 2 + q⁻¹` times the value of a loop of a double
edge. -/
theorem closeStrands_expansion {a b : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) :
    closeStrands v (homMk (doubleEdgeExpansion a b) (expansion_mem a b)) =
      ((power v 2 + 2 + power v (-2)) *
        (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
          power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
          power v (-18))) • 𝟙 (strandsObj v 0) := by
  have e : (homMk (doubleEdgeExpansion a b) (expansion_mem a b) :
      strandsObj v 2 ⟶ strandsObj v 2) = (a * b) • doubleEdge v := by
    rw [homMk_expansion, doubleEdge]
    match_scalars <;> grind
  rw [e, map_smul, closeStrands_doubleEdge, smul_smul]
  congr 1
  grind

/-- The three inverses, when `v` is not a root of unity. -/
theorem exists_inverses {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    ∃ a b k : F, Inverses q a b k := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  have h := doubleLoop_scalar_ne_zero q
  simp only [mul_ne_zero_iff] at h
  exact ⟨_, _, _, inv_mul_cancel₀ h.1.1.2, inv_mul_cancel₀ h.1.1.1, inv_mul_cancel₀ h.1.2⟩

end FurtherTheory.G2Spider
