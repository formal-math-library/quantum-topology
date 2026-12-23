import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# Existence of relative left adjoints

Let `G : D ⟶ C` be a map over `S` for which cylinders lift from their ends `1` as in
`InfinityCat.relComma.isInitialOver_src`, for instance a map of Cartesian fibrations that
preserves Cartesian edges. If every object `c` has an arrow `c ⟶ G d` that is universal within
its fibre, then these arrows extend to a map `F : C ⟶ D` over `S` with a transformation from the
identity of `C` to `F ≫ G` over the constant one on `S`: a left adjoint of `G` relative to `S`
(Lurie, *Higher algebra*, Proposition 7.3.2.6). In the proof of spectral localisation this makes
the left adjoints of pullback along the projections coherent in the finite set.

## Main results

* `InfinityCat.relComma.exists_section`: a choice of universal arrows extends to a section.
* `InfinityCat.exists_relativeLeftAdjoint`: the relative left adjoint and its unit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace relComma

variable {C D S : SSet.{u}} {q : C ⟶ S} {p : D ⟶ S} {G : D ⟶ C}

/-- A choice of arrows that are initial over their sources extends to a section of the source
map. -/
theorem exists_section (m : C _⦋0⦌ → (relComma q p G) _⦋0⦌)
    (hm : ∀ c, (src q p G).app _ (m c) = c) (hinit : ∀ c, IsInitialOver (src q p G) (m c)) :
    ∃ s : C ⟶ relComma q p G, s ≫ src q p G = 𝟙 C ∧ ∀ c, s.app _ c = m c := by
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex m
  obtain ⟨s, hs, hsπ⟩ := IsInitialOver.exists_extension (π := src q p G) (vertexSubcomplex C)
    mem_vertexSubcomplex f
    (𝟙 C) (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const y
      change (src q p G).app d (f.app d _) = C.map _ v
      refine (congrArg ((src q p G).app d) (NatTrans.naturality_apply f
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (⟨v, mem_vertexSubcomplex v⟩ : (vertexSubcomplex C : SSet.{u}) _⦋0⦌))).trans ?_
      rw [hf, NatTrans.naturality_apply, hm]))
    (fun n b _ _ => by rw [hf]; exact hinit _)
  exact ⟨s, hsπ, fun c =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) ⟨c, mem_vertexSubcomplex c⟩).trans
      (hf c)⟩

end relComma

variable {C D S : SSet.{u}} {q : C ⟶ S} {p : D ⟶ S} {G : D ⟶ C}

/-- A map over the base that respects a transport of cylinders has a relative left adjoint as
soon as every object has an arrow into its image that is universal within the fibre: there are
`F : C ⟶ D` over the base and a transformation from the identity to `F ≫ G` over the constant
one, whose components are those arrows. -/
theorem exists_relativeLeftAdjoint [Quasicategory S] [InnerFibration q] [InnerFibration p]
    (hG : G ≫ q = p) {𝒞 : C _⦋1⦌ → Prop} {𝒟 : D _⦋1⦌ → Prop}
    (hC : HasRelativeTransport q 𝒞) (hD : HasRelativeTransport p 𝒟)
    (hC₀ : ∀ x, 𝒞 (C.σ 0 x)) (hD₀ : ∀ x, 𝒟 (D.σ 0 x))
    (hG₁ : ∀ e, 𝒟 e → 𝒞 (G.app _ e))
    (m : C _⦋0⦌ → (relComma q p G) _⦋0⦌) (hm : ∀ c, (relComma.src q p G).app _ (m c) = c)
    (huniv : ∀ c, relComma.IsFibrewiseUniversal (m c)) :
    ∃ (F : C ⟶ D) (η : Δ[1] ⊗ C ⟶ C), F ≫ p = q ∧ endIncl 0 C ≫ η = 𝟙 C ∧
      endIncl 1 C ≫ η = F ≫ G ∧ η ≫ q = snd _ _ ≫ q ∧
      ∀ c : C _⦋0⦌, relComma.cod (SSet.const (X := Δ[0]) (m c)) = SSet.const (F.app _ c) ∧
        relComma.arrow (SSet.const (X := Δ[0]) (m c)) = Δ[1] ◁ SSet.const c ≫ η := by
  obtain ⟨s, hs, hsm⟩ := relComma.exists_section m hm fun c =>
    relComma.isInitialOver_src hG hC hD hC₀ hD₀ hG₁ (huniv c)
  have hFp : relComma.cod s ≫ p = q := by
    rw [← relComma.src_comp_proj, hs, Category.id_comp]
  refine ⟨relComma.cod s, relComma.arrow s, hFp, ?_, relComma.endIncl_one_arrow s, ?_, fun c => ?_⟩
  · rw [relComma.endIncl_zero_arrow, hs]
  · rw [relComma.arrow_comp_proj, hFp]
  · have e : SSet.const (X := Δ[0]) (m c) = SSet.const (X := Δ[0]) c ≫ s := by
      rw [const_comp, hsm]
    rw [e, relComma.cod_comp, relComma.arrow_comp, const_comp]
    exact ⟨rfl, rfl⟩

end InfinityCat
