import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.BilinearDomain.EdgesIntoZero
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SpanDiagram.InertPatterns

/-!
# Sections on a member with a point after it

The points of one member which may stop being live have coCartesian sections in the tuples with
one entry while live and in the empty tuples after.  As the empty tuples are final over the base,
these sections are the sections on the member alone.

## Main definitions and results

* `InfinityCat.PointedTuple.levelPoints P`, with `InfinityCat.PointedTuple.aliveEnd P`.
* `InfinityCat.IsCoCartesianFamily.descends_aliveEnd`.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat

/-- An edge whose target is in a fibre of relatively final vertices is coCartesian. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_of_final_target {X S : SSet.{w}}
    [Quasicategory S] {p : X ⟶ S} (hp : IsCoCartesianFibration p) (e : X _⦋1⦌)
    (hfin : ∀ x : X _⦋0⦌, p.app _ x = p.app _ (X.δ 0 e) → IsFinalOver p x) :
    IsCoCartesianEdge p e := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨e₀, he₀, he₀p, hco⟩ := hp.2 (X.δ 1 e) (p.app _ e) (δ_naturality_apply p 1 e).symm
  have ht : p.app _ (X.δ 0 e₀) = p.app _ (X.δ 0 e) := by
    rw [δ_naturality_apply, δ_naturality_apply, he₀p]
  obtain ⟨g, hg⟩ := (hfin _ rfl).exists_edge_over ht
  obtain ⟨σ, hσ, -⟩ := IsFinalOver.exists_simplex (π := p) (n := 0) ![g.edge, e, e₀] (by
      intro j k hjk
      fin_cases j <;> fin_cases k
      all_goals first
        | exact absurd hjk (by decide)
        | exact g.tgt_eq.trans rfl
        | exact g.src_eq.trans rfl
        | exact he₀.symm)
    (by
      refine cast (congrArg (IsFinalOver p) ?_) (hfin _ rfl)
      exact g.tgt_eq.symm.trans (congrArg (fun r => X.map r g.edge) (congrArg Quiver.Hom.op
        (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) by
          ext i; fin_cases i; rfl))))
    (S.σ 1 (p.app _ e)) (fun i => by
      fin_cases i
      · refine Eq.trans ?_ hg.symm
        rw [δ_naturality_apply]
        exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
      · exact δ_comp_σ_self_apply (i := (1 : Fin 2)) _
      · exact (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).trans he₀p.symm)
  have hinv : IsCoCartesianEdge p g.edge := by
    obtain ⟨I⟩ := ((hfin _ ht).isInvertibleEdge (hfin _ rfl) g (by
      rw [hg, ht])).nonempty_invStruct
    exact isCoCartesianEdge_of_invStruct p ⟨I.ofEq rfl⟩
  have h := IsCoCartesianEdge.long_of_triangle hp.1 σ
    ((congrArg (IsCoCartesianEdge p) (hσ 2)).mpr hco)
    ((congrArg (IsCoCartesianEdge p) (hσ 0)).mpr hinv)
  exact (congrArg (IsCoCartesianEdge p) (hσ 1)).mp h

/-- Over an empty tuple every vertex of a coCartesian family is final over the base. -/
theorem IsCoCartesianFamily.isFinalOver_zero {X S : SSet.{w}} [Quasicategory S]
    {q : X ⟶ S ⊗ NFin.{w}} (hq : IsCoCartesianFamily q) (s : S _⦋0⦌) (x : X _⦋0⦌)
    (hx : q.app _ x = (s, NFin.pt 0)) : IsFinalOver q x := by
  have := quasicategory_tensor_NFin S
  have hpt : (lift (SSet.const s) (𝟙 NFin.{w})).app (op ⦋0⦌) (NFin.pt 0) = (s, NFin.pt 0) :=
    Prod.ext (InitialVertex.const_app_zero (X := NFin.{w}) s _) rfl
  let e := fibreIsoOfIsPullback (isPullback_familyFibre q s) (NFin.pt 0)
  refine hq.1.isFinalOver_of_isStronglyFinal_fibre
    (z := (⟨x, (vertex_mem_fibre_iff q _ x).2 (hx.trans hpt.symm)⟩ :
      (fibre q ((lift (SSet.const s) (𝟙 NFin.{w})).app _ (NFin.pt 0)) : SSet.{w}) _⦋0⦌))
    fun n σ _ => ?_
  obtain ⟨τ, hτ⟩ := Operators.exists_extension_fibre_zero ⟨_, familyFibreProj q s, hq.2 s⟩
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{w}).Subcomplex).ι (σ ≫ e.inv)
  exact ⟨τ ≫ e.hom, by rw [reassoc_of% hτ, Iso.inv_hom_id, Category.comp_id]⟩

/-- Over an empty tuple a coCartesian family has a vertex. -/
theorem IsCoCartesianFamily.exists_vertex_zero {X S : SSet.{w}} {q : X ⟶ S ⊗ NFin.{w}}
    (hq : IsCoCartesianFamily q) (s : S _⦋0⦌) : ∃ x, q.app _ x = (s, NFin.pt 0) := by
  obtain ⟨g, -⟩ := Operators.exists_extension_fibre_zero ⟨_, familyFibreProj q s, hq.2 s⟩
    (⊥ : (Δ[0] : SSet.{w}).Subcomplex).ι
    { app := fun _ ↦ ↾fun y ↦ y.2.elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ y.2.elim }
  let y := g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨y.1.1, Prod.ext ((vertex_mem_fibre_iff _ _ _).1 y.1.2)
    ((vertex_mem_fibre_iff _ _ _).1 y.2)⟩

namespace PointedTuple

variable {B : SSet.{w}}

/-- The one position is live at the live level. -/
abbrev levelLive (_ : Fin 1) (a : Level.{w}) : Prop :=
  a.down = 0

/-- The points of one member that may stop being live. -/
def levelPoints (P : Over B) : SSet.{w} :=
  livePoints levelLive.{w} fun _ => P

/-- The base of the points of one member: one position while live, none after. -/
def levelBase (P : Over B) : levelPoints P ⟶ B ⊗ NFin.{w} :=
  CartesianMonoidalCategory.lift (livePoints.baseMap _ _)
    (livePoints.chainMap _ _ ≫ nerveMap levelPositions)

/-- The member at the live level. -/
def aliveEnd (P : Over B) : P.left ⟶ levelPoints P where
  app d := ↾fun x =>
    ({ chain := (Functor.const _).obj ⟨0⟩
       base := P.hom.app d x
       point := fun _ _ θ _ => P.left.map θ x
       point_map := fun _ _ _ θ φ _ _ => (Functor.map_comp_apply P.left θ φ x).symm
       point_over := fun _ _ θ _ => NatTrans.naturality_apply P.hom θ x } :
      LivePoint levelLive.{w} (fun _ => P) d)
  naturality d d' φ := ConcreteCategory.hom_ext _ _ fun x => by
    refine LivePoint.ext' ?_ ?_ fun i m θ h h' => ?_
    · rfl
    · exact NatTrans.naturality_apply P.hom φ x
    · exact (Functor.map_comp_apply P.left φ θ x).symm

theorem aliveEnd_point (P : Over B) {d m : SimplexCategoryᵒᵖ} (x : P.left.obj d) (i : Fin 1)
    (θ : d ⟶ m) (h) :
    (livePoints.toPoint ((aliveEnd P).app d x)).point i θ h = P.left.map θ x :=
  rfl

instance mono_aliveEnd (P : Over B) : Mono (aliveEnd P) :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun x y h => by
    have e := LivePoint.point_congr (i := (0 : Fin 1)) (θ := 𝟙 d) (θ' := 𝟙 d) h rfl
      (fun _ => rfl) fun _ => rfl
    exact (Functor.map_id_apply P.left d x).symm.trans (e.trans (Functor.map_id_apply P.left d y))

/-- A simplex that is live throughout comes from the member. -/
theorem mem_range_aliveEnd (P : Over B) {d : SimplexCategoryᵒᵖ} (z : (levelPoints P).obj d)
    (h : ∀ k, ((livePoints.toPoint z).chain.obj k).down = 0) :
    z ∈ (Subcomplex.range (aliveEnd P)).obj d := by
  refine ⟨(livePoints.toPoint z).point (0 : Fin 1) (𝟙 d) fun k => h _, ?_⟩
  refine LivePoint.ext' ?_ ?_ fun i m θ h₁ h₂ => ?_
  · exact CategoryTheory.Functor.ext (fun k => (Level.ext (h k)).symm)
      fun _ _ _ => Subsingleton.elim _ _
  · exact ((livePoints.toPoint z).point_over (0 : Fin 1) (𝟙 d) fun k => h _).trans
      (Functor.map_id_apply B d _)
  · refine ((livePoints.toPoint z).point_map (0 : Fin 1) (𝟙 d) θ (fun k => h _)
      fun k => h _).trans ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact LivePoint.point_congr rfl (Category.id_comp θ) _ _

/-- A simplex that is not in the member is not live at its last vertex. -/
theorem last_ne_zero_of_notMem (P : Over B) {d : SimplexCategoryᵒᵖ}
    (z : (levelPoints P).obj d) (h : z ∉ (Subcomplex.range (aliveEnd P)).obj d) :
    ((livePoints.toPoint z).chain.obj (Fin.last _)).down ≠ 0 := fun hl =>
  h (mem_range_aliveEnd P z fun k => le_antisymm
    (((livePoints.toPoint z).chain.map (homOfLE (Fin.le_last k))).down.trans hl.le)
    (Fin.zero_le _))

/-- A vertex that is not live lies over an empty tuple. -/
theorem levelBase_app_of_ne_zero (P : Over B) (b : (levelPoints P) _⦋0⦌)
    (h : ((livePoints.toPoint b).chain.obj 0).down ≠ 0) :
    (levelBase P).app _ b = ((livePoints.toPoint b).base, NFin.pt 0) :=
  Prod.ext rfl (ComposableArrows.ext₀ (congrArg FinPtd.of (if_neg h)))

variable [Quasicategory B] {E : SSet.{w}} {q : E ⟶ B ⊗ NFin.{w}}

/-- **Sections on the member are those on its points with a level.** -/
theorem _root_.InfinityCat.IsCoCartesianFamily.descends_aliveEnd (hq : IsCoCartesianFamily q)
    (P : Over B) : MarkedPair.Descends q (levelBase P) (aliveEnd P) := by
  have := quasicategory_tensor_NFin B
  rw [MarkedPair.descends_iff_extends hq.1]
  refine ⟨le_top, fun T T' f hf => ?_⟩
  let C := levelPoints P
  let R := MarkedPair.rim (Subcomplex.range (aliveEnd P)) ⊤ T'
  -- the vertices
  let cst : ∀ d : SimplexCategoryᵒᵖ, (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ d := fun d =>
    (SimplexCategory.const d.unop ⦋0⦌ 0).op
  let vtx : ∀ (d : SimplexCategoryᵒᵖ) (_ : Fin (d.unop.len + 1)), d ⟶ op ⦋0⦌ := fun d k =>
    (SimplexCategory.const ⦋0⦌ d.unop k).op
  have hvtx : ∀ (d : SimplexCategoryᵒᵖ) (k : Fin (d.unop.len + 1)) (b : (C ⊗ T) _⦋0⦌),
      (C ⊗ T).map (vtx d k) ((C ⊗ T).map (cst d) b) = b := fun d k b => by
    rw [← Functor.map_comp_apply, show cst d ≫ vtx d k = 𝟙 _ from
      Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), Functor.map_id_apply]
  have hdead : ∀ b : (C ⊗ T) _⦋0⦌, b ∉ R.obj (op ⦋0⦌) →
      ((livePoints.toPoint b.1).chain.obj 0).down ≠ 0 := fun b hb h =>
    hb (MarkedPair.mem_rim.2 ⟨trivial, Or.inr (mem_range_aliveEnd P b.1 fun k => by
      rw [show k = 0 from Subsingleton.elim (α := Fin 1) _ _]; exact h)⟩)
  have hval : ∀ b : (C ⊗ T) _⦋0⦌, ∃ x : E _⦋0⦌,
      q.app _ x = (levelBase P).app _ b.1 ∧ ∀ h : b ∈ R.obj (op ⦋0⦌), x = f.app _ ⟨b, h⟩ := by
    intro b
    by_cases hb : b ∈ R.obj (op ⦋0⦌)
    · exact ⟨f.app _ ⟨b, hb⟩, hf.app_eq ⟨b, hb⟩, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := hq.exists_vertex_zero (livePoints.toPoint b.1).base
      exact ⟨x, hx.trans (levelBase_app_of_ne_zero P b.1 (hdead b hb)).symm,
        fun h => absurd h hb⟩
  choose m hm₁ hm₂ using hval
  let Z₀ : (C ⊗ T).Subcomplex :=
    { obj := fun d => {x | ∃ b : (C ⊗ T) _⦋0⦌, x = (C ⊗ T).map (cst d) b}
      map := by
        rintro d d' φ _ ⟨b, rfl⟩
        exact ⟨b, ((Functor.map_comp_apply (C ⊗ T) _ φ b).symm).trans
          (congrArg (fun r => (C ⊗ T).map r b) (Quiver.Hom.unop_inj (Subsingleton.elim
            (α := d'.unop ⟶ ⦋0⦌) _ _)))⟩ }
  let g₀ : (Z₀ : SSet.{w}) ⟶ E :=
    { app := fun d => ↾fun x => E.map (cst d) (m ((C ⊗ T).map (vtx d 0) x.1))
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun ⟨x, b, hb⟩ => by
        subst hb
        change E.map (cst d') (m ((C ⊗ T).map (vtx d' 0) ((C ⊗ T).map φ ((C ⊗ T).map (cst d) b)))) =
          E.map φ (E.map (cst d) (m ((C ⊗ T).map (vtx d 0) ((C ⊗ T).map (cst d) b))))
        rw [← Functor.map_comp_apply (C ⊗ T) (cst d) φ, show cst d ≫ φ = cst d' from
          Quiver.Hom.unop_inj (Subsingleton.elim (α := d'.unop ⟶ ⦋0⦌) _ _), hvtx, hvtx,
          ← Functor.map_comp_apply E, show cst d ≫ φ = cst d' from
          Quiver.Hom.unop_inj (Subsingleton.elim (α := d'.unop ⟶ ⦋0⦌) _ _)] }
  have hg₀ : ∀ (d : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj d) (hx : x ∈ R.obj d)
      (hx' : x ∈ Z₀.obj d), f.app d ⟨x, hx⟩ = g₀.app d ⟨x, hx'⟩ := by
    intro d x hx hx'
    obtain ⟨b, rfl⟩ := id hx'
    have hbR : b ∈ R.obj (op ⦋0⦌) := hvtx d 0 b ▸ R.map (vtx d 0) hx
    change _ = E.map (cst d) (m ((C ⊗ T).map (vtx d 0) ((C ⊗ T).map (cst d) b)))
    rw [hvtx, hm₂ b hbR]
    exact NatTrans.naturality_apply f (cst d) (⟨b, hbR⟩ : (R : SSet.{w}) _⦋0⦌)
  obtain ⟨k, hk, hk₀⟩ := exists_desc_sup R Z₀ f g₀ hg₀
  have hkv : k ≫ q = (R ⊔ Z₀).ι ≫ fst C T ≫ levelBase P := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx'⟩ => ?_
    rcases hx' with hx | hx
    · exact (congrArg (q.app d) (hk d x hx)).trans (hf.app_eq ⟨x, hx⟩)
    · obtain ⟨b, rfl⟩ := id hx
      refine (congrArg (q.app d) (hk₀ d _ hx)).trans ?_
      change q.app d (E.map (cst d) (m ((C ⊗ T).map (vtx d 0) ((C ⊗ T).map (cst d) b)))) = _
      rw [NatTrans.naturality_apply, hvtx, hm₁]
      exact (NatTrans.naturality_apply (fst C T ≫ levelBase P) (cst d) b).symm
  have hall : ∀ b : (C ⊗ T) _⦋0⦌, b ∈ (R ⊔ Z₀).obj (op ⦋0⦌) := fun b => Or.inr ⟨b, by
    rw [show cst (op ⦋0⦌) = 𝟙 _ from
      Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), Functor.map_id_apply]⟩
  obtain ⟨F, hF, hFq⟩ := IsFinalOver.exists_extension (R ⊔ Z₀) hall k _ hkv fun n b _ hbA => by
    let l := (C ⊗ T).map (vtx (op ⦋n + 1⦌) (Fin.last (n + 1))) b
    refine hq.isFinalOver_zero (livePoints.toPoint l.1).base _ ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hkv (op ⦋0⦌)) ⟨l, hall l⟩).trans ?_
    refine levelBase_app_of_ne_zero P l.1 ?_
    have hb : b.1 ∉ (Subcomplex.range (aliveEnd P)).obj (op ⦋n + 1⦌) := fun h =>
      hbA (Or.inl (MarkedPair.mem_rim.2 ⟨trivial, Or.inr h⟩))
    exact last_ne_zero_of_notMem P b.1 hb
  let F' : (MarkedPair.over T (⊤ : C.Subcomplex) : SSet.{w}) ⟶ E := Subfunctor.ι _ ≫ F
  have hFR : ∀ (d : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj d) (hx : x ∈ R.obj d),
      F'.app d ⟨x, hx.1⟩ = f.app d ⟨x, hx⟩ := fun d x hx =>
    (congrArg (fun φ => φ.app d ⟨x, Or.inl hx⟩) hF).trans (hk d x hx)
  refine ⟨F', ⟨by rw [Category.assoc, hFq], fun e he => ?_⟩, hFR⟩
  by_cases heR : e.1 ∈ R.obj (op ⦋1⦌)
  · exact (congrArg (IsCoCartesianEdge q) (hFR _ e.1 heR)).mpr (hf.edge ⟨e.1, heR⟩ he)
  · refine hq.1.isCoCartesianEdge_of_final_target _ fun x hx => ?_
    let l := (C ⊗ T).δ 0 e.1
    refine hq.isFinalOver_zero (livePoints.toPoint l.1).base x (hx.trans ?_)
    rw [← δ_naturality_apply F']
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFq (op ⦋0⦌)) l).trans ?_
    refine levelBase_app_of_ne_zero P l.1 ?_
    have hb : e.1.1 ∉ (Subcomplex.range (aliveEnd P)).obj (op ⦋1⦌) := fun h =>
      heR (MarkedPair.mem_rim.2 ⟨trivial, Or.inr h⟩)
    exact last_ne_zero_of_notMem P e.1.1 hb

end PointedTuple

end InfinityCat
