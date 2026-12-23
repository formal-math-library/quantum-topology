import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.CoherentOver
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# Horns of a coherent nerve over a simplex of a nerve, at any vertex

For a functor `G` that is constant on edges, the values of a simplex of the coherent nerve lie
over the morphisms of its image in the nerve of the target of `G`.  The partial diagram of a horn
`Λ[n + 2, k]` over a simplex `τ` of that nerve therefore lies over `τ`, whatever the vertex `k`,
and a coherent diagram over `τ` is a simplex over `τ`.

## Main results

* `FoundationalLemmas.CoherentNerve.sigma_map_app_hornDiagram`: the values of the horn.
* `FoundationalLemmas.CoherentNerve.exists_over_hornDiagram`: the family of morphisms over which
  they lie, and the simplices defined by diagrams over it.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet
open CoherentNerve

namespace FoundationalLemmas.CoherentNerve

variable {C : Type (max u w)} [Category.{v} C] [SimplicialCategory C]
  {D : Type (max u v w)} [Category.{w} D] {G : C ⥤ D} (hG : IsConstantOnEdges G)

/-- The image under `G` of the value of a simplex of the coherent nerve at a vertex of the chains
from `i` to `j` is, with its source and target, the morphism from `i` to `j` of the chain of
morphisms that the simplex defines. -/
theorem sigma_map_app_eq_toNerveApp {m : ℕ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C)
    {a b : ULift.{v} (Fin (m + 1))} (hab : a ≤ b) (s : (Chains a b).obj (op ⦋0⦌)) :
    (⟨G.obj (S.obj ⟨a⟩), G.obj (S.obj ⟨b⟩),
        G.map ((homEquiv' _ _).symm ((S.map ⟨a⟩ ⟨b⟩).app _ s))⟩ : Σ A B : D, A ⟶ B) =
      ⟨(toNerveApp hG m S).obj a.down, (toNerveApp hG m S).obj b.down,
        (toNerveApp hG m S).map (homOfLE (show a.down ≤ b.down from hab))⟩ :=
  congrArg (fun f : G.obj (S.obj ⟨a⟩) ⟶ G.obj (S.obj ⟨b⟩) => (⟨_, _, f⟩ : Σ A B : D, A ⟶ B))
    (map_app_vertex_eq_map_edgePath hG S hab s)

variable {pG : SimplicialNerve C ⟶ nerve D}
  (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
    pG.app d S = toNerveApp hG d.unop.len S)
  {n : ℕ} {k : Fin (n + 3)} (σ₀ : (Λ[n + 2, k] : SSet.{max u v w}) ⟶ SimplicialNerve C)
  (τ : Δ[n + 2] ⟶ nerve D) (hτ : σ₀ ≫ pG = Λ[n + 2, k].ι ≫ τ)

include hpG hτ

/-- If a horn lies over `τ`, the collapsed simplex at `c` lies over the image of `τ` under the
map that moves `c` towards the missing vertex. -/
theorem toNerveApp_hornCollapse (c : Fin (n + 3)) (hc : c ≠ k) :
    toNerveApp hG (n + 2) (hornCollapse σ₀ c hc) =
      (nerve D).map (Quiver.Hom.op (SimplexCategory.Hom.mk (skipTo k {c} (by simpa using hc.symm)) :
          ⦋n + 2⦌ ⟶ ⦋n + 2⦌)) (SSet.yonedaEquiv τ) :=
  (hpG (op ⦋n + 2⦌) _).symm.trans
    ((congrArg (fun φ : (Λ[n + 2, k] : SSet.{max u v w}) ⟶ nerve D =>
      φ.app (op ⦋n + 2⦌) (hornSimplex k
        (SimplexCategory.Hom.mk (skipTo k {c} (by simpa using hc.symm))) c hc
        (skipTo_ne k {c} (by simpa using hc.symm) (Finset.mem_singleton_self c)))) hτ).trans
      (app_objEquiv_symm τ _))

/-- For a horn over `τ`, the image under `G` of the value of its partial diagram at a vertex of
the chains from `a` to `b` is, with its source and target, the morphism of `τ` from `a` to `b`. -/
theorem sigma_map_app_hornDiagram (a b : ULift.{v} (Fin (n + 3))) (hab : a ≤ b)
    (s : (Chains a b).obj (op ⦋0⦌)) (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up k)
    (h : s ∈ (Chains.avoid c a b).obj (op ⦋0⦌)) :
    (⟨G.obj (hornObj σ₀ a), G.obj (hornObj σ₀ b),
        G.map ((homEquiv' _ _).symm ((HornDiagram.ofHorn σ₀).app a b _ s c hc h))⟩ :
        Σ A B : D, A ⟶ B) =
      ⟨(yonedaEquiv τ : ComposableArrows D (n + 2)).obj a.down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).obj b.down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).map
          (homOfLE (show a.down ≤ b.down from hab))⟩ := by
  have hc' : c.down ≠ k := fun e => hc (ULift.ext _ _ e)
  have hk : k ∉ ({c.down} : Finset (Fin (n + 3))) := by simpa using hc'.symm
  have hne : ∀ x : ULift.{v} (Fin (n + 3)), x ≠ c → skipTo k {c.down} hk x.down = x.down :=
    fun x hx => skipTo_of_notMem k {c.down} hk
      (by simpa using fun e : x.down = c.down => hx (ULift.ext _ _ e))
  have ha := hne a (Chains.ne_of_mem_avoid h).1
  have hb := hne b (Chains.ne_of_mem_avoid h).2
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 3)))) C :=
    hornCollapse σ₀ c.down hc'
  have e1 : (⟨hornObj σ₀ a, hornObj σ₀ b, (HornDiagram.ofHorn σ₀).app a b _ s c hc h⟩ :
      Σ X Y : C, (sHom X Y).obj (op ⦋0⦌)) = ⟨S.obj ⟨a⟩, S.obj ⟨b⟩, (S.map ⟨a⟩ ⟨b⟩).app _ s⟩ :=
    mk_sCast _ _ _
  refine ((congrArg (fun p : Σ X Y : C, (sHom X Y).obj (op ⦋0⦌) =>
    (⟨G.obj p.1, G.obj p.2.1, G.map ((homEquiv' p.1 p.2.1).symm p.2.2)⟩ : Σ A B : D, A ⟶ B))
      e1).trans (sigma_map_app_eq_toNerveApp hG S hab s)).trans ?_
  refine (congrArg (fun F : ComposableArrows D (n + 2) =>
    (⟨F.obj a.down, F.obj b.down, F.map (homOfLE (show a.down ≤ b.down from hab))⟩ :
      Σ A B : D, A ⟶ B)) (toNerveApp_hornCollapse hG hpG σ₀ τ hτ c.down hc')).trans ?_
  have key : ∀ (x y : Fin (n + 3)) (hxy : x ≤ y), x = a.down → y = b.down →
      (⟨(yonedaEquiv τ : ComposableArrows D (n + 2)).obj x,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).obj y,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).map (homOfLE hxy)⟩ : Σ A B : D, A ⟶ B) =
      ⟨(yonedaEquiv τ : ComposableArrows D (n + 2)).obj a.down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).obj b.down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).map
          (homOfLE (show a.down ≤ b.down from hab))⟩ := by
    rintro _ _ hxy rfl rfl
    rfl
  exact key _ _ ((skipTo k {c.down} hk).monotone hab) ha hb

/-- For a horn over `τ`, the functor `G` sends its object at `a` to the vertex of `τ` at `a`. -/
theorem map_hornObj (a : ULift.{v} (Fin (n + 3))) :
    G.obj (hornObj σ₀ a) = (yonedaEquiv τ : ComposableArrows D (n + 2)).obj a.down := by
  obtain ⟨c, hck, hca⟩ : ∃ c : Fin (n + 3), c ≠ k ∧ c ≠ a.down := by
    obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({k, a.down} : Finset (Fin (n + 3)))) (t := Finset.univ)
      (lt_of_le_of_lt Finset.card_le_two (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.2.1, hc.2.2⟩
  exact congrArg Sigma.fst (sigma_map_app_hornDiagram hG hpG σ₀ τ hτ a a le_rfl
    (Chains.id a _) (ULift.up c) (fun e => hck (congrArg ULift.down e))
    (fun i hi => hca (congrArg ULift.down (Set.mem_singleton_iff.1 hi))))

/-- For a horn over `τ` there is a compatible family of morphisms `T a b` of `D`, transports of
the morphisms of `τ`, over which all values of its partial diagram lie, and such that every
coherent diagram with the same objects lying over it defines a simplex over `τ`. -/
theorem exists_over_hornDiagram :
    ∃ T : ∀ a b : ULift.{v} (Fin (n + 3)),
        a ≤ b → (G.obj (hornObj σ₀ a) ⟶ G.obj (hornObj σ₀ b)),
      (∀ (a b : ULift.{v} (Fin (n + 3))) (hab : a ≤ b),
        (⟨_, _, T a b hab⟩ : Σ A B : D, A ⟶ B) =
          ⟨(yonedaEquiv τ : ComposableArrows D (n + 2)).obj a.down,
            (yonedaEquiv τ : ComposableArrows D (n + 2)).obj b.down,
            (yonedaEquiv τ : ComposableArrows D (n + 2)).map
              (homOfLE (show a.down ≤ b.down from hab))⟩) ∧
      (∀ (a c b : ULift.{v} (Fin (n + 3))) (h₁ : a ≤ c) (h₂ : c ≤ b),
        T a c h₁ ≫ T c b h₂ = T a b (h₁.trans h₂)) ∧
      (∀ (a b : ULift.{v} (Fin (n + 3))) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ)
        (s : (Chains a b).obj d) (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up k)
        (h : s ∈ (Chains.avoid c a b).obj d),
        Over G (T a b hab) ((HornDiagram.ofHorn σ₀).app a b d s c hc h)) ∧
      ∀ F : Diagram (hornObj σ₀),
        (∀ (a b : ULift.{v} (Fin (n + 3))) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ)
          (s : (Chains a b).obj d), Over G (T a b hab) (F.app a b d s)) →
        SSet.yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌) ≫ pG = τ := by
  have hobj := map_hornObj hG hpG σ₀ τ hτ
  refine ⟨fun a b hab => eqToHom (hobj a) ≫
    (yonedaEquiv τ : ComposableArrows D (n + 2)).map
      (homOfLE (show a.down ≤ b.down from hab)) ≫ eqToHom (hobj b).symm,
    fun a b hab => sigma_mk_eqToHom_comp_eq (hobj a) (hobj b).symm _, ?_, ?_, ?_⟩
  · intro a c b h₁ h₂
    exact eqToHom_map_comp_eqToHom_map (yonedaEquiv τ : ComposableArrows D (n + 2))
      (homOfLE (show a.down ≤ c.down from h₁)) (homOfLE (show c.down ≤ b.down from h₂))
      (hobj a) (hobj c) (hobj b)
  · intro a b hab d s c hc h i
    rw [← (HornDiagram.ofHorn σ₀).app_map a b (SimplexCategory.const ⦋0⦌ d.unop i).op s c hc h]
    exact hom_eq_of_sigma_mk_eq
      ((sigma_map_app_hornDiagram hG hpG σ₀ τ hτ a b hab _ c hc _).trans
        (sigma_mk_eqToHom_comp_eq (hobj a) (hobj b).symm _).symm)
  · intro F hF
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
    refine (hpG (op ⦋n + 2⦌) F.toFunctor).trans ?_
    refine CategoryTheory.Functor.ext (fun a => hobj ⟨a⟩) fun a b f => ?_
    have hab : (ULift.up a : ULift.{v} (Fin (n + 3))) ≤ ULift.up b := (leOfHom f : a ≤ b)
    have h := (over_zero_iff G _ _).1 (hF (ULift.up a) (ULift.up b) hab (op ⦋0⦌)
      (homEquiv' _ _ (edgePath (ULift.up a) (ULift.up b) hab)))
    refine Eq.trans ?_ h
    change G.map ((underlying F.toFunctor).map (edgePath (ULift.up a) (ULift.up b) _)) = _
    rw [underlying_map]
    rfl

end FoundationalLemmas.CoherentNerve
