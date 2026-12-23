import Canon.Lemmas.FoundationalLemmas.CoherentProduct.TopBox
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesProducts
import Canon.Lemmas.InfinityCat.CoherentBoundaryLifting

/-!
# Joint lifting up to homotopy into a product of mapping objects

Let `G` be constant on edges, out of a simplicial category whose mapping objects are Kan
complexes.  Suppose that, over a morphism `β`, composition with morphisms `p i : X ⟶ Y i` gives a
bijection from the simplices of maps from `Z` to `X` to the families of simplices of maps from
`Z` to the `Y i`, and that edges join the `p i` to morphisms `e i`.  Then composition with the
`e i` is a homotopy equivalence on these simplices, so maps prescribed on the boundary of a cube
of chains, with the homotopies to their composites, extend to the cube.

## Main results

* `FoundationalLemmas.CoherentNerve.kanComplex_overComplex`
* `FoundationalLemmas.CoherentNerve.exists_cubeMaps`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory Limits
open CoherentNerve

namespace FoundationalLemmas.CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type w} [Category D]
  {G : C ⥤ D}

/-- Postcomposition with a simplex of the interval traced by an edge of a mapping object. -/
noncomputable def postEdge {Z X Y : C} (ε : (sHom X Y) _⦋1⦌) :
    sHom Z X ⊗ (Δ[1] : SSet.{v}) ⟶ sHom Z Y :=
  sHom Z X ◁ SSet.yonedaEquiv.symm ε ≫ sHomComp Z X Y

/-- Over a vertex of the interval, an edge gives the constant simplex at one of its ends. -/
theorem yonedaEquiv_symm_app_const {X Y : C} (ε : (sHom X Y) _⦋1⦌) (f : X ⟶ Y) (i : Fin 2)
    (hf : (sHom X Y).δ i.rev ε = homEquiv' X Y f) (d : SimplexCategoryᵒᵖ) :
    (SSet.yonedaEquiv.symm ε).app d
      (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ i)) = constSimplex f d := by
  refine Eq.trans ?_ (congrArg ((sHom X Y).map (d.unop.const ⦋0⦌ 0).op) hf)
  refine Eq.trans ?_ (Functor.map_comp_apply (sHom X Y) _ _ ε)
  change (sHom X Y).map (SimplexCategory.const d.unop ⦋1⦌ i).op ε = _
  rw [← op_comp]
  congr 2
  ext l
  fin_cases i <;> rfl

/-- An edge of a mapping object whose first end lies over `γ` lies over it. -/
theorem over_edge (hG : IsConstantOnEdges G) {X Y : C} (ε : (sHom X Y) _⦋1⦌) (f : X ⟶ Y)
    (hf : (sHom X Y).δ 1 ε = homEquiv' X Y f) : Over G (G.map f) ε := by
  intro i
  have h : G.map ((homEquiv' X Y).symm ((sHom X Y).δ 1 ε)) = G.map f := by
    rw [hf, Equiv.symm_apply_apply]
  fin_cases i
  · refine Eq.trans ?_ h
    exact congrArg (fun θ => G.map ((homEquiv' X Y).symm ((sHom X Y).map θ ε)))
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by
        fin_cases l; rfl))))
  · refine Eq.trans ?_ ((hG ε).symm.trans h)
    exact congrArg (fun θ => G.map ((homEquiv' X Y).symm ((sHom X Y).map θ ε)))
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by
        fin_cases l; rfl))))

/-- The simplices of a mapping Kan complex over a given morphism form a Kan complex: in a filler
of a horn every vertex is joined by an edge to the vertex at the missing face. -/
theorem kanComplex_overComplex (hG : IsConstantOnEdges G) {X Y : C} [KanComplex (sHom X Y)]
    (γ : G.obj X ⟶ G.obj Y) : KanComplex (overComplex G γ : SSet.{v}) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  obtain ⟨σ₀, hσ₀⟩ := hf.exists_desc
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (σ₀ ≫ (overComplex G γ).ι)
  have hover : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{v}).obj d),
      Over G γ (σ.app d x) := by
    intro d x
    refine (over_iff_vertices G _ _).2 fun l => (over_zero_iff G _ _).2 ?_
    rw [← NatTrans.naturality_apply σ]
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), (Δ[n + 1] : SSet.{v}).map
        (SimplexCategory.const ⦋0⦌ d.unop l).op x = stdSimplex.obj₀Equiv.symm j :=
      ⟨_, (stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
    have hi : G.map ((homEquiv' X Y).symm (σ.app _ (stdSimplex.obj₀Equiv.symm i))) = γ := by
      refine (over_zero_iff G _ _).1 ?_
      have h0 : (stdSimplex.obj₀Equiv.symm i : (Δ[n + 1] : SSet.{v}) _⦋0⦌) ∈
          (Λ[n + 1, i] : SSet.Subcomplex.{v} _).obj _ := by
        rw [mem_horn_iff]
        intro hu
        obtain ⟨q, hq⟩ := exists_ne i
        rcases Set.eq_univ_iff_forall.1 hu q with ⟨l, hl⟩ | hqi
        · exact hq (hl.symm.trans rfl)
        · exact hq hqi
      have h1 := congrArg (fun φ : (Λ[n + 1, i] : SSet.{v}) ⟶ sHom X Y =>
        φ.app (op ⦋0⦌) ⟨_, h0⟩) hσ
      exact h1 ▸ (σ₀.app (op ⦋0⦌) ⟨_, h0⟩).2
    rw [hj]
    rcases le_total i j with hij | hji
    · have h := hG (σ.app _ (stdSimplex.edge (n + 1) i j hij))
      rw [← δ_naturality_apply, ← δ_naturality_apply] at h
      refine Eq.trans ?_ hi
      refine Eq.trans (congrArg (fun v => G.map ((homEquiv' X Y).symm (σ.app _ v))) ?_)
        (h.symm.trans (congrArg (fun v => G.map ((homEquiv' X Y).symm (σ.app _ v))) ?_))
      all_goals
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
    · have h := hG (σ.app _ (stdSimplex.edge (n + 1) j i hji))
      rw [← δ_naturality_apply, ← δ_naturality_apply] at h
      refine Eq.trans ?_ hi
      refine Eq.trans (congrArg (fun v => G.map ((homEquiv' X Y).symm (σ.app _ v))) ?_)
        (h.trans (congrArg (fun v => G.map ((homEquiv' X Y).symm (σ.app _ v))) ?_))
      all_goals
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
  refine ⟨Subcomplex.lift σ (by rintro d _ ⟨x, rfl⟩; exact hover d x), fun j hj => ?_⟩
  rw [← cancel_mono (overComplex G γ).ι]
  change stdSimplex.δ j ≫ σ = _
  rw [← hσ₀ j hj, Category.assoc, hσ, horn.ι_ι_assoc]

variable [∀ X Y : C, KanComplex (sHom X Y)] (hG : IsConstantOnEdges G) {n : ℕ} {Z X : C}
  {Y : Fin n → C} (p e : ∀ i, X ⟶ Y i) (ε : ∀ i, (sHom X (Y i)) _⦋1⦌)
  (hε₁ : ∀ i, (sHom X (Y i)).δ 1 (ε i) = homEquiv' X (Y i) (p i))
  (hε₀ : ∀ i, (sHom X (Y i)).δ 0 (ε i) = homEquiv' X (Y i) (e i))
  (β : G.obj Z ⟶ G.obj X)
  (hjoint : ∀ (d : SimplexCategoryᵒᵖ) (g : ∀ i, (sHom Z (Y i)).obj d),
    (∀ i, Over G (β ≫ G.map (p i)) (g i)) →
      ∃! f : (sHom Z X).obj d, Over G β f ∧ ∀ i, sComp f (constSimplex (p i) d) = g i)
  {J : Type v} [LinearOrder J] {z o t : J} (hzo : z < o) (hcov : ∀ x, x < t → x ≤ o)
  (hot : o < t) (a : (cubeBoundary z o : SSet.{v}) ⟶ sHom Z X)
  (ha : ∀ d s, Over G β (a.app d s)) (g : ∀ i, (topBox z o t : SSet.{v}) ⟶ sHom Z (Y i))
  (hg : ∀ i d s, Over G (β ≫ G.map (e i)) ((g i).app d s))
  (hge : ∀ (i : Fin n) (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d)
    (hs : s ∈ (cubeBoundary z o).obj d)
    (hs' : Chains.comp s (Chains.edge o t hot.le d) ∈ (topBox z o t).obj d),
    (g i).app d ⟨_, hs'⟩ = sComp (a.app d ⟨s, hs⟩) (constSimplex (e i) d))

include hG hε₁ hε₀ hjoint hzo hcov ha hg hge

/-- Maps over `β` given on the boundary of the cube of chains from `z` to `o`, and maps over the
composites with the `e i` given on the boxes of the cube of chains from `z` to `t` and agreeing
with them, extend to the cubes, agreeing on all chains continued by the path from `o` to `t`. -/
theorem exists_cubeMaps :
    ∃ (φ : Chains z o ⟶ sHom Z X) (ψ : ∀ i, Chains z t ⟶ sHom Z (Y i)),
      (∀ d s (hs : s ∈ (cubeBoundary z o).obj d), φ.app d s = a.app d ⟨s, hs⟩) ∧
      (∀ d s, Over G β (φ.app d s)) ∧
      (∀ i d s (hs : s ∈ (topBox z o t).obj d), (ψ i).app d s = (g i).app d ⟨s, hs⟩) ∧
      (∀ i d s, Over G (β ≫ G.map (e i)) ((ψ i).app d s)) ∧
      ∀ i (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d),
        (ψ i).app d (Chains.comp s (Chains.edge o t hot.le d)) =
          sComp (φ.app d s) (constSimplex (e i) d) := by
  classical
  have hpe : ∀ i, G.map (e i) = G.map (p i) := fun i => by
    have h := hG (ε i)
    rw [hε₁, hε₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h.symm
  let B : Fin n → SSet.{v} := fun i => overComplex G (β ≫ G.map (p i))
  let A : SSet.{v} := overComplex G β
  have : KanComplex A := kanComplex_overComplex hG β
  have : ∀ i, KanComplex (B i) := fun i => kanComplex_overComplex hG _
  have : KanComplex (∏ᶜ B) := SigmaInfinity.kanComplex_pi B
  -- the homotopy from the composites with the `p i` to those with the `e i`
  let H : A ⊗ Δ[1] ⟶ ∏ᶜ B := Pi.lift fun i =>
    Subcomplex.lift ((overComplex G β).ι ▷ Δ[1] ≫ postEdge (ε i)) (by
      rintro d _ ⟨x, rfl⟩
      exact Over.sComp x.1.2 (((over_edge hG (ε i) (p i) (hε₁ i)).map
        (stdSimplex.objEquiv x.2).op)))
  have hHπ : ∀ i d x, ((H ≫ Pi.π B i).app d x).1 = sComp x.1.1
      ((SSet.yonedaEquiv.symm (ε i)).app d x.2 : (sHom X (Y i)).obj d) := by
    intro i d x
    rw [Pi.lift_π]
    rfl
  have hH₀ : ∀ i d (s : A.obj d),
      ((ι₀ ≫ H ≫ Pi.π B i).app d s).1 = sComp s.1 (constSimplex (p i) d) := fun i d s =>
    (hHπ i d (ι₀.app d s)).trans (congrArg (sComp s.1)
      (yonedaEquiv_symm_app_const (ε i) (p i) 0 (hε₁ i) d))
  have hH₁ : ∀ i d (s : A.obj d),
      ((ι₁ ≫ H ≫ Pi.π B i).app d s).1 = sComp s.1 (constSimplex (e i) d) := fun i d s =>
    (hHπ i d (ι₁.app d s)).trans (congrArg (sComp s.1)
      (yonedaEquiv_symm_app_const (ε i) (e i) 1 (hε₀ i) d))
  -- the inverse of composition with the `p i`
  choose r hr hruniq using fun (d : SimplexCategoryᵒᵖ) (b : (∏ᶜ B).obj d) =>
    hjoint d (fun i => ((Pi.π B i).app d b).1) fun i => ((Pi.π B i).app d b).2
  let R : ∏ᶜ B ⟶ A :=
    { app := fun d => ↾fun b => ⟨r d b, (hr d b).1⟩
      naturality := fun d d' θ => by
        ext b
        refine Subtype.ext (hruniq d' _ _ ⟨(hr d b).1.map θ, fun i => ?_⟩).symm
        rw [← map_constSimplex (p i) θ, ← sComp_map, (hr d b).2 i]
        exact (congrArg Subtype.val (NatTrans.naturality_apply (Pi.π B i) θ b)).symm }
  have hR₀ : ι₀ ≫ H ≫ R = 𝟙 A := by
    ext d s
    refine Subtype.ext (hruniq d _ _ ⟨s.2, fun i => ?_⟩).symm
    exact (hH₀ i d s).symm
  have hR₁ : ι₀ ≫ (R ▷ Δ[1] ≫ H) = 𝟙 (∏ᶜ B) := by
    refine Pi.hom_ext _ _ fun i => ?_
    ext d b
    refine Subtype.ext ((hH₀ i d (R.app d b)).trans ?_)
    exact (hr d b).2 i
  -- the data on the boxes
  let b₀ : Chains z o ⟶ ∏ᶜ B := Pi.lift fun i => Subcomplex.lift
    (Subcomplex.lift (ι₀ ≫ appendMap hzo hot) (by
      rintro d _ ⟨u, rfl⟩
      exact appendMap_app_mem_topBox hzo hot _ (Or.inr fun l => rfl)) ≫ g i) (by
      rintro d _ ⟨u, rfl⟩
      exact hpe i ▸ hg i d _)
  let bS : (cubeBoundary z o : SSet.{v}) ⊗ Δ[1] ⟶ ∏ᶜ B := Pi.lift fun i => Subcomplex.lift
    (Subcomplex.lift ((cubeBoundary z o).ι ▷ Δ[1] ≫ appendMap hzo hot) (by
      rintro d _ ⟨x, rfl⟩
      exact appendMap_app_mem_topBox hzo hot _ (Or.inl x.1.2)) ≫ g i) (by
      rintro d _ ⟨u, rfl⟩
      exact hpe i ▸ hg i d _)
  have hb₀ : ∀ i d s, (((b₀ ≫ Pi.π B i).app d s).1 : (sHom Z (Y i)).obj d) = (g i).app d
      ⟨(appendMap hzo hot).app d (ι₀.app d s),
        appendMap_app_mem_topBox hzo hot _ (Or.inr fun l => rfl)⟩ := by
    intro i d s
    rw [Pi.lift_π]
    rfl
  have hbS : ∀ i d x, (((bS ≫ Pi.π B i).app d x).1 : (sHom Z (Y i)).obj d) = (g i).app d
      ⟨(appendMap hzo hot).app d (x.1.1, x.2),
        appendMap_app_mem_topBox hzo hot _ (Or.inl x.1.2)⟩ := by
    intro i d x
    rw [Pi.lift_π]
    rfl
  have hgc : ∀ i d (s s' : (Chains z t).obj d) (_ : s = s') (hs : s ∈ (topBox z o t).obj d)
      (hs' : s' ∈ (topBox z o t).obj d), (g i).app d ⟨s, hs⟩ = (g i).app d ⟨s', hs'⟩ := by
    rintro i d s _ rfl hs hs'
    rfl
  obtain ⟨y, b, hy, hb0, hbS', hb1⟩ := InfinityCat.exists_extension_of_homotopyEquiv
    (ι₁ ≫ H) R (H ≫ R) hR₀ (Category.assoc _ _ _).symm (R ▷ Δ[1] ≫ H) hR₁ rfl
    (cubeBoundary z o) (Subcomplex.lift a (by rintro d _ ⟨s, rfl⟩; exact ha d s)) b₀ bS
    (Pi.hom_ext _ _ fun i => by
      ext d s
      exact Subtype.ext ((hbS i d (ι₀.app d s)).trans (hb₀ i d s.1).symm))
    (Pi.hom_ext _ _ fun i => by
      ext d s
      refine Subtype.ext ((hbS i d (ι₁.app d s)).trans (Eq.trans ?_
        (hH₁ i d ⟨a.app d s, ha d s⟩).symm))
      have hone := appendMap_app_of_one hzo hot
        ((s.1, (ι₁.app d s).2) : (Chains z o ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
        (fun l => rfl)
      have hmem : Chains.comp s.1 (Chains.edge o t hot.le d) ∈ (topBox z o t).obj d :=
        hone ▸ appendMap_app_mem_topBox hzo hot _ (Or.inl s.2)
      exact (hgc i d _ _ hone _ hmem).trans (hge i d s.1 s.2 hmem))
  let χ : Chains z t ⟶ ∏ᶜ B :=
    CartesianMonoidalCategory.lift (cutLeftMap o hzo.le) (Chains.indicator o z t) ≫ b
  refine ⟨y ≫ (overComplex G β).ι, fun i => χ ≫ Pi.π B i ≫ (overComplex G _).ι,
    fun d s hs => congrArg (fun φ : (cubeBoundary z o : SSet.{v}) ⟶ A => (φ.app d ⟨s, hs⟩).1) hy,
    fun d s => (y.app d s).2, fun i d s hs => ?_,
    fun i d s => (hpe i).symm ▸ ((χ ≫ Pi.π B i).app d s).2, fun i d s => ?_⟩
  · have hrec := appendMap_app_cutLeft_indicator hzo hcov hot s
    rcases cutLeft_mem_cubeBoundary hzo hcov s hs with hav | hcut
    · have hx := eq_ι₀_app_of_forall_eq_zero (X := Chains z o)
        (Chains.cutLeft o hzo.le s, (Chains.indicator o z t).app d s) fun l => by
          rw [Chains.asOrderHom_indicator_app, if_neg (hav l)]
      have h := congrArg (fun φ : Chains z o ⟶ ∏ᶜ B =>
        ((φ ≫ Pi.π B i).app d (Chains.cutLeft o hzo.le s)).1) hb0
      refine Eq.trans ?_ (h.trans ((hb₀ i d _).trans
        (hgc i d _ _ ((congrArg _ hx.symm).trans hrec) _ _)))
      exact congrArg (fun x => ((b ≫ Pi.π B i).app d x).1) hx
    · exact (congrArg (fun φ : (cubeBoundary z o : SSet.{v}) ⊗ Δ[1] ⟶ ∏ᶜ B =>
        ((φ ≫ Pi.π B i).app d (⟨Chains.cutLeft o hzo.le s, hcut⟩,
          (Chains.indicator o z t).app d s)).1) hbS').trans
        ((hbS i d _).trans (hgc i d _ _ hrec _ _))
  · have hx := (eq_ι₁_app_of_forall_eq_one (X := Chains z o)
      (Chains.cutLeft o hzo.le (Chains.comp s (Chains.edge o t hot.le d)),
        (Chains.indicator o z t).app d (Chains.comp s (Chains.edge o t hot.le d)))
      fun l => by
        rw [Chains.asOrderHom_indicator_app]
        exact if_pos (Or.inl (s.obj l).right)).trans
      (congrArg (fun w => (ι₁ : Chains z o ⟶ _).app d w) (Chains.cutLeft_comp s _ hzo.le))
    refine Eq.trans (congrArg (fun x => ((b ≫ Pi.π B i).app d x).1) hx) ?_
    exact (congrArg (fun φ : Chains z o ⟶ ∏ᶜ B => ((φ ≫ Pi.π B i).app d s).1) hb1).trans
      (hH₁ i d (y.app d s))

end FoundationalLemmas.CoherentNerve
