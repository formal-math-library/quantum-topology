import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.BoxData
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.CubeMaps
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.Overs
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.Terminal
import Canon.Lemmas.InfinityCat.CoherentCartesian

/-!
# Relative products in coherent nerves

Let `G` be constant on edges, out of a simplicial category `C` whose mapping objects are Kan
complexes.  If over every morphism the composites with morphisms `p i : X ⟶ Y i` identify the
simplices of maps into `X` with the families of simplices of maps into the `Y i`, and the `p i`
are joined to morphisms `e i` by edges of mapping objects, then the edges of the `e i` exhibit `X`
as a product relative to the map from the coherent nerve to the nerve (Lurie, *Higher Algebra*,
Proposition 2.1.1.27).

## Main results

* `FoundationalLemmas.CoherentNerve.isRelativeProduct_ofNerve`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet
open CoherentNerve

namespace FoundationalLemmas.CoherentNerve

section Boundary

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {k : ℕ}

/-- Two horns at the last vertex with the same restriction `ω₀` to the boundary of the opposite
face have, with the same objects, the same values on the chains that avoid the last vertex. -/
theorem sigma_app_ofHorn_congr (ω₀ : (∂Δ[k + 1] : SSet.{max u v}) ⟶ SimplicialNerve C)
    (σ σ' : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max u v}) ⟶ SimplicialNerve C)
    (hσ : ∀ m (s : (∂Δ[k + 1] : SSet.{max u v}).obj m)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max u v}).obj m),
      t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 → σ.app m t = ω₀.app m s)
    (hσ' : ∀ m (s : (∂Δ[k + 1] : SSet.{max u v}).obj m)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max u v}).obj m),
      t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 → σ'.app m t = ω₀.app m s)
    {a b : ULift.{v} (Fin (k + 3))} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (c : ULift.{v} (Fin (k + 3))) (hc : c ≠ ULift.up (Fin.last (k + 2)))
    (h : s ∈ (Chains.avoid c a b).obj d)
    (hl : s ∈ (Chains.avoid (ULift.up (Fin.last (k + 2))) a b).obj d) :
    (⟨hornObj σ a, hornObj σ b, (HornDiagram.ofHorn σ).app a b d s c hc h⟩ :
        Σ X Y : C, (sHom X Y).obj d) =
      ⟨hornObj σ' a, hornObj σ' b, (HornDiagram.ofHorn σ').app a b d s c hc h⟩ := by
  have hc' : c.down ≠ Fin.last (k + 2) := fun e => hc (ULift.ext _ _ e)
  have ha : a.down ∉ ({c.down, Fin.last (k + 2)} : Finset (Fin (k + 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => (Chains.ne_of_mem_avoid h).1 (ULift.ext _ _ e),
      fun e => (Chains.ne_of_mem_avoid hl).1 (ULift.ext _ _ e)⟩
  let e : ⦋k + 2⦌ ⟶ ⦋k + 2⦌ :=
    SimplexCategory.Hom.mk (skipTo a.down {c.down, Fin.last (k + 2)} ha)
  let e' : ⦋k + 2⦌ ⟶ ⦋k + 1⦌ := e ≫ SimplexCategory.σ (Fin.last (k + 1))
  have hec : ∀ i, e.toOrderHom i ≠ c.down :=
    skipTo_ne a.down _ ha (Finset.mem_insert_self _ _)
  have hel : ∀ i, e.toOrderHom i ≠ Fin.last (k + 2) :=
    skipTo_ne a.down _ ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hfac : ∀ i, (Fin.last (k + 2)).succAbove (e'.toOrderHom i) = e.toOrderHom i := by
    intro i
    change (Fin.last (k + 2)).succAbove ((Fin.last (k + 1)).predAbove (e.toOrderHom i)) = _
    have hi : (e.toOrderHom i : Fin (k + 3)).val < k + 2 := by
      refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (e.toOrderHom i).isLt) fun hv => hel i ?_
      exact Fin.ext hv
    rw [Fin.succAbove_last, Fin.predAbove_of_le_castSucc _ _ (by
      rw [Fin.le_def, Fin.val_castSucc, Fin.val_last]
      omega)]
    exact Fin.castSucc_castPred _ _
  have hmem : stdSimplex.objEquiv.symm e' ∈
      (∂Δ[k + 1] : SSet.Subcomplex.{max u v} _).obj (op ⦋k + 2⦌) := by
    intro hs
    obtain ⟨i, hi⟩ := hs (c.down.castPred hc')
    apply hec i
    rw [← hfac i, Fin.succAbove_last]
    exact (congrArg Fin.castSucc hi).trans (Fin.castSucc_castPred _ _)
  have heq : (stdSimplex.δ.{max u v} (Fin.last (k + 2))).app (op ⦋k + 2⦌)
      (stdSimplex.objEquiv.symm e') = stdSimplex.objEquiv.symm e := by
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hfac))
  have key : ∀ ρ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max u v}) ⟶ SimplicialNerve C,
      (∀ m (s : (∂Δ[k + 1] : SSet.{max u v}).obj m)
        (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max u v}).obj m),
        t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 → ρ.app m t = ω₀.app m s) →
      (⟨hornObj ρ a, hornObj ρ b, (HornDiagram.ofHorn ρ).app a b d s c hc h⟩ :
          Σ X Y : C, (sHom X Y).obj d) =
        chainValue (ω₀.app (op ⦋k + 2⦌) ⟨_, hmem⟩) d ⟨a, b, s⟩ := by
    intro ρ hρ
    rw [← hρ _ ⟨_, hmem⟩ (hornSimplex (Fin.last (k + 2)) e c.down hc' hec) heq.symm,
      ← map_hornCollapse ρ c.down hc' e hec, chainValue_map]
    have hp := Chains.sigma_push_eq e.toOrderHom.uliftMap s fun i x hx => by
      apply ULift.ext
      refine skipTo_of_notMem a.down _ ha ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hxc => h i ((ULift.ext _ _ hxc : x = c) ▸ hx),
        fun hxc => hl i ((ULift.ext _ _ hxc : x = ULift.up _) ▸ hx)⟩
    exact (mk_sCast _ _ _).trans (congrArg (chainValue (hornCollapse ρ c.down hc') d) hp).symm
  exact (key σ hσ).trans (key σ' hσ').symm

end Boundary

/-- Composites of pairs of simplices that are equal with their objects are equal with their
objects. -/
theorem sigma_sComp_congr {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {X Y W X' Y' W' : C} {d : SimplexCategoryᵒᵖ} {p : (sHom X Y).obj d} {q : (sHom Y W).obj d}
    {p' : (sHom X' Y').obj d} {q' : (sHom Y' W').obj d}
    (hp : (⟨X, Y, p⟩ : Σ A B : C, (sHom A B).obj d) = ⟨X', Y', p'⟩)
    (hq : (⟨Y, W, q⟩ : Σ A B : C, (sHom A B).obj d) = ⟨Y', W', q'⟩) :
    (⟨X, W, sComp p q⟩ : Σ A B : C, (sHom A B).obj d) = ⟨X', W', sComp p' q'⟩ := by
  cases hp
  cases hq
  rfl

variable {C : Type (max u w)} [Category.{v} C] [SimplicialCategory C]
  [∀ A B : C, KanComplex (sHom A B)] {D : Type (max u v w)} [Category.{w} D]
  (G : C ⥤ D) (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
  (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
    pG.app d S = toNerveApp hG d.unop.len S)
  {m : ℕ} {X : C} {Y : Fin m → C} (p e : ∀ i, X ⟶ Y i)
  (hpath : ∀ i, ∃ ε : (sHom X (Y i)) _⦋1⦌, (sHom X (Y i)).δ 1 ε = homEquiv' X (Y i) (p i) ∧
    (sHom X (Y i)).δ 0 ε = homEquiv' X (Y i) (e i))
  (hjoint : ∀ (Z : C) (β : G.obj Z ⟶ G.obj X) (d : SimplexCategoryᵒᵖ)
    (g : ∀ i, (sHom Z (Y i)).obj d), (∀ i, Over G (β ≫ G.map (p i)) (g i)) →
      ∃! f : (sHom Z X).obj d, Over G β f ∧ ∀ i, sComp f (constSimplex (p i) d) = g i)

include hG hpG hpath hjoint

/-- Let composition with the morphisms `p i : X ⟶ Y i` identify, over every morphism, the
simplices of maps into `X` with the families of simplices of maps into the `Y i`, and let edges
join the `p i` to the morphisms `e i`.  Then the edges of the `e i` exhibit the vertex of `X` as
a product relative to the map from the coherent nerve to the nerve. -/
theorem isRelativeProduct_ofNerve :
    InfinityCat.IsRelativeProduct pG ((ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X))
      fun i => (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (e i)) := by
  classical
  intro k ω₀ σ τ₀ τ hlast hedge hface hω₀ hσ hτ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨ω, h₁, h₂⟩ := exists_fill_boundary_of_terminal G hG pG hpG
      (fun Z β d => by
        obtain ⟨f, hf, huniq⟩ := hjoint Z β d (fun i => i.elim0) fun i => i.elim0
        exact ⟨f, hf.1, fun f' hf' => huniq f' ⟨hf', fun i => i.elim0⟩⟩) k ω₀ τ₀ hlast hω₀
    exact ⟨ω, h₁, h₂, fun i => i.elim0⟩
  choose ε hε₁ hε₀ using hpath
  let z : ULift.{v} (Fin (k + 3)) := ULift.up 0
  let o : ULift.{v} (Fin (k + 3)) := ULift.up (Fin.last (k + 1)).castSucc
  let t : ULift.{v} (Fin (k + 3)) := ULift.up (Fin.last (k + 2))
  have hz : ∀ x, z ≤ x := fun x => Fin.zero_le x.down
  have ht : ∀ x, x ≤ t := fun x => Fin.le_last x.down
  have hzo : z < o := by
    change (0 : Fin (k + 3)) < (Fin.last (k + 1)).castSucc
    rw [Fin.lt_def]
    simp
  have hot : o < t := Fin.castSucc_lt_last _
  have hcov : ∀ x, x < t → x ≤ o := fun x hx => Fin.le_castSucc_iff.2 (by
    rw [Fin.succ_last]
    exact hx)
  -- the two ends of the edges
  have hkey : ∀ i, (⟨hornObj (σ i) o, hornObj (σ i) t, (homEquiv' _ _).symm
      ((HornDiagram.ofHorn (σ i)).app o t (op ⦋0⦌) (Chains.edge o t hot.le (op ⦋0⦌)) z
        (hzo.trans hot).ne (Chains.mem_avoid_of_gt hzo _))⟩ : Σ A B : C, A ⟶ B) =
        ⟨X, Y i, e i⟩ := by
    intro i
    have key := HornDiagram.sigma_ofHorn_edge (σ i) o.down t.down hot.le z
      (hzo.trans hot).ne (Chains.mem_avoid_of_gt hzo _)
      (horn.edge (k + 2) (Fin.last (k + 2)) o.down t.down hot.le (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega)))
      (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
        fun l => by fin_cases l <;> rfl))))
    rw [hedge i] at key
    exact key.trans (congrArg (fun f : X ⟶ Y i => (⟨X, Y i, f⟩ : Σ A B : C, A ⟶ B))
      (underlying_ofOrderFunctor_map_edgePath _ _ _ _))
  choose T hTτ hT hPT hTF using fun i =>
    exists_over_hornDiagram hG hpG (σ i) (τ i) (hσ i).symm
  let i₀ : Fin m := ⟨0, hm⟩
  have hobj : ∀ i (a : ULift.{v} (Fin (k + 3))), a ≠ t →
      hornObj (σ i) a = hornObj (σ i₀) a := by
    intro i a ha
    obtain ⟨c, hct, hca⟩ : ∃ c : ULift.{v} (Fin (k + 3)), c ≠ t ∧ c ≠ a := by
      by_cases h : a = z
      · exact ⟨o, hot.ne, h ▸ hzo.ne'⟩
      · exact ⟨z, (hzo.trans hot).ne, Ne.symm h⟩
    exact congrArg Sigma.fst (sigma_app_ofHorn_congr ω₀ (σ i) (σ i₀) (hface i) (hface i₀)
      (Chains.id a (op ⦋0⦌)) c hct (fun l hl => hca (Set.mem_singleton_iff.1 hl))
      (fun l hl => ha (Set.mem_singleton_iff.1 hl).symm))
  have hT₀ : ∀ i, (⟨_, _, T i z o hzo.le⟩ : Σ A B : D, A ⟶ B) =
      ⟨_, _, T i₀ z o hzo.le⟩ := by
    have e₀ : ∀ i, (⟨_, _, T i z o hzo.le⟩ : Σ A B : D, A ⟶ B) =
        ⟨(SSet.yonedaEquiv τ₀ : ComposableArrows D (k + 1)).obj 0,
          (SSet.yonedaEquiv τ₀ : ComposableArrows D (k + 1)).obj (Fin.last (k + 1)),
          (SSet.yonedaEquiv τ₀ : ComposableArrows D (k + 1)).map (homOfLE (Fin.zero_le _))⟩ := by
      intro i
      have h := congrArg SSet.yonedaEquiv (hτ i)
      rw [stdSimplex.yonedaEquiv_δ_comp] at h
      refine (hTτ i z o hzo.le).trans ?_
      rw [← h]
      have key : ∀ (x y : Fin (k + 3)) (hxy : x ≤ y), x = z.down → y = o.down →
          (⟨(SSet.yonedaEquiv (τ i) : ComposableArrows D (k + 2)).obj z.down,
            (SSet.yonedaEquiv (τ i) : ComposableArrows D (k + 2)).obj o.down,
            (SSet.yonedaEquiv (τ i) : ComposableArrows D (k + 2)).map
              (homOfLE (show z.down ≤ o.down from hzo.le))⟩ : Σ A B : D, A ⟶ B) =
          ⟨(SSet.yonedaEquiv (τ i) : ComposableArrows D (k + 2)).obj x,
            (SSet.yonedaEquiv (τ i) : ComposableArrows D (k + 2)).obj y,
            (SSet.yonedaEquiv (τ i) : ComposableArrows D (k + 2)).map (homOfLE hxy)⟩ := by
        rintro _ _ hxy rfl rfl
        rfl
      exact key _ _ ((Fin.strictMono_succAbove (Fin.last (k + 2))).monotone
        (Fin.zero_le (Fin.last (k + 1)))) (by rw [Fin.succAbove_last]; rfl)
        (by rw [Fin.succAbove_last])
    exact fun i => (e₀ i).trans (e₀ i₀).symm
  have hX : ∀ i, hornObj (σ i) o = X := fun i => congrArg Sigma.fst (hkey i)
  have hY : ∀ i, hornObj (σ i) t = Y i := fun i => congrArg (fun q => q.2.1) (hkey i)
  let Z : C := hornObj (σ i₀) z
  let β : G.obj Z ⟶ G.obj X := T i₀ z o hzo.le ≫ eqToHom (congrArg G.obj (hX i₀))
  have hβ : ∀ i, (⟨_, _, T i z o hzo.le⟩ : Σ A B : D, A ⟶ B) = ⟨_, _, β⟩ := by
    intro i
    refine (hT₀ i).trans ?_
    have key : ∀ (B : D) (h : G.obj (hornObj (σ i₀) o) = B),
        (⟨_, _, T i₀ z o hzo.le⟩ : Σ A B : D, A ⟶ B) =
          ⟨_, _, T i₀ z o hzo.le ≫ eqToHom h⟩ := by
      rintro _ rfl
      simp
    exact key _ _
  choose a g ha hg hge ha₁ ha₂ hfill using fun i => exists_boundaryMaps hzo hcov hot
    (HornDiagram.ofHorn (σ i)) G (T i) (hT i) (fun a b hab d s c hc h => hPT i a b hab d s c hc h)
    (hobj i z (hzo.trans hot).ne) (hX i) (hY i) β (hβ i) (e i) (hkey i) hz ht
  have hagree : ∀ i (d : SimplexCategoryᵒᵖ) (s : (cubeBoundary z o : SSet.{v}).obj d),
      (a i).app d s = (a i₀).app d s := by
    rintro i d ⟨s, hs⟩
    refine eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1
      (show (⟨Z, X, (a i).app d ⟨s, hs⟩⟩ : Σ A B : C, (sHom A B).obj d) =
        ⟨Z, X, (a i₀).app d ⟨s, hs⟩⟩ from ?_)).2)).2
    rcases id hs with ⟨c, h₁, h₂, h | h⟩
    · exact (ha₁ i d s hs c (h₂.trans hot).ne h).trans ((sigma_app_ofHorn_congr ω₀ (σ i) (σ i₀)
        (hface i) (hface i₀) s c (h₂.trans hot).ne h (Chains.mem_avoid_of_lt hot s)).trans
          (ha₁ i₀ d s hs c (h₂.trans hot).ne h).symm)
    · obtain ⟨s₁, s₂, rfl⟩ : ∃ s₁ s₂, Chains.comp (c := c) s₁ s₂ = s :=
        ⟨_, _, Chains.comp_cutLeft_cutRight h₁.le h₂.le s h⟩
      refine (ha₂ i d c h₁ h₂ s₁ s₂ hs).trans ((sigma_sComp_congr ?_ ?_).trans
        (ha₂ i₀ d c h₁ h₂ s₁ s₂ hs).symm)
      · exact sigma_app_ofHorn_congr ω₀ (σ i) (σ i₀) (hface i) (hface i₀) s₁ o hot.ne _
          (Chains.mem_avoid_of_lt (h₂.trans hot) s₁)
      · exact sigma_app_ofHorn_congr ω₀ (σ i) (σ i₀) (hface i) (hface i₀) s₂ z
          (hzo.trans hot).ne _ (Chains.mem_avoid_of_lt hot s₂)
  obtain ⟨φ, ψ, hφ, hφo, hψ, hψo, hψe⟩ := exists_cubeMaps hG p e ε hε₁ hε₀ β (hjoint Z β)
    hzo hcov hot (a i₀) (ha i₀) g hg (fun i d s hs hs' =>
      (hge i d s hs hs').trans (congrArg (sComp · _) (hagree i d ⟨s, hs⟩)))
  choose F hF hFφ hFT using fun i => hfill i φ (ψ i)
    (fun d s hs => (hφ d s hs).trans (hagree i d ⟨s, hs⟩).symm) hφo (hψ i) (hψo i) (hψe i)
  let σ' : Fin m → (Δ[k + 2] ⟶ SimplicialNerve C) := fun i =>
    SSet.yonedaEquiv.symm ((F i).toFunctor : (SimplicialNerve C) _⦋k + 2⦌)
  have hext : ∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' i = σ i := fun i =>
    ι_comp_yonedaEquiv_symm_toFunctor _ (σ i) (HornDiagram.ofHorn (σ i))
      (HornDiagram.isFace_ofHorn (σ i)) (F i) (hF i)
  have hover : ∀ i, σ' i ≫ pG = τ i := fun i => hTF i (F i) (hFT i)
  have hcommon : ∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ σ' i =
      stdSimplex.δ (Fin.last (k + 2)) ≫ σ' i₀ := by
    intro i
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [σ']
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine enrichedFunctor_ext_of_sigma fun x y d s => ?_
    let x' : ULift.{v} (Fin (k + 3)) := faceMap k (Fin.last (k + 2)) x.as
    let y' : ULift.{v} (Fin (k + 3)) := faceMap k (Fin.last (k + 2)) y.as
    let s' : (Chains x' y').obj d := Chains.push (faceMap k (Fin.last (k + 2))) s
    have hl : s' ∈ (Chains.avoid t x' y').obj d :=
      Chains.push_mem_avoid _ _ (faceMap_ne k (Fin.last (k + 2))) s
    change (⟨hornObj (σ i) x', hornObj (σ i) y', (F i).app x' y' d s'⟩ :
      Σ A B : C, (sHom A B).obj d) =
        ⟨hornObj (σ i₀) x', hornObj (σ i₀) y', (F i₀).app x' y' d s'⟩
    have hyt : y' < t := lt_of_le_of_ne (ht y') (Chains.ne_of_mem_avoid hl).2
    clear_value s'
    generalize x' = A, y' = B at s' hl hyt ⊢
    rcases eq_or_lt_of_le (hz A) with rfl | hA
    · rcases eq_or_lt_of_le (hcov B hyt) with rfl | hB
      · exact (hFφ i d s').trans (hFφ i₀ d s').symm
      · rw [hF i z B d s' o hot.ne (Chains.mem_avoid_of_lt hB s'),
          hF i₀ z B d s' o hot.ne (Chains.mem_avoid_of_lt hB s')]
        exact sigma_app_ofHorn_congr ω₀ (σ i) (σ i₀) (hface i) (hface i₀) s' o hot.ne _ hl
    · rw [hF i A B d s' z (hzo.trans hot).ne (Chains.mem_avoid_of_gt hA s'),
        hF i₀ A B d s' z (hzo.trans hot).ne (Chains.mem_avoid_of_gt hA s')]
      exact sigma_app_ofHorn_congr ω₀ (σ i) (σ i₀) (hface i) (hface i₀) s' z
        (hzo.trans hot).ne _ hl
  refine ⟨stdSimplex.δ (Fin.last (k + 2)) ≫ σ' i₀, ?_, by rw [Category.assoc, hover, hτ],
    fun i => ⟨σ' i, hext i, hover i, hcommon i⟩⟩
  ext d ⟨x, hx⟩
  have hmem : (stdSimplex.δ (Fin.last (k + 2))).app d x ∈
      (Λ[k + 2, Fin.last (k + 2)] : SSet.Subcomplex.{max u v w} _).obj d := by
    rw [mem_horn_iff]
    intro hu
    simp only [boundary, Set.mem_ofPred_eq] at hx
    obtain ⟨c, hc⟩ := not_forall.1 hx
    rcases Set.eq_univ_iff_forall.1 hu c.castSucc with ⟨l, hl⟩ | hcl
    · refine hc ⟨l, Fin.castSucc_injective _ ?_⟩
      rw [← hl]
      exact (congrFun Fin.succAbove_last _).symm
    · exact (Fin.castSucc_lt_last c).ne hcl
  refine Eq.trans ?_ (hface i₀ d ⟨x, hx⟩ ⟨_, hmem⟩ rfl)
  exact congrArg (fun φ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{max u v w}) ⟶ SimplicialNerve C =>
    φ.app d ⟨_, hmem⟩) (hext i₀)

end FoundationalLemmas.CoherentNerve
