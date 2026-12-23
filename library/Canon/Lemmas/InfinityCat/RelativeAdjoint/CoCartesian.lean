import Canon.Lemmas.InfinityCat.ColimitFamily
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Relative left adjoints preserve coCartesian edges

Let `G : D ⟶ C` be a map over `S` and let `s` be a section of the source map of the relative
comma object whose values are initial over `C`, so that `cod s` is a left adjoint of `G` relative
to `S`.  Then `cod s` carries coCartesian edges to coCartesian edges (Lurie, *Higher algebra*,
Proposition 7.3.2.6).  No Cartesian edges occur in the argument: a horn in `D` that starts with
the image of an edge of `C` is lifted to the comma object by means of the invertible arrows,
which are final over `D`, filled in `C`, and the filler is lifted back by initiality.

For pullback of crystals this gives that the pushforwards which exist fibre by fibre commute
with base change.

## Main results

* `InfinityCat.relComma.isFinalOver_cod`: invertible arrows are final over `D`.
* `InfinityCat.relComma.isCoCartesianEdge_cod_app`: the left adjoint preserves coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {C D S : SSet.{u}}

/-- The retraction of a horn onto its edge from the vertex `0` to the vertex `1`. -/
def hornEdgeRetraction (n : ℕ) : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[1] :=
  Λ[n + 2, 0].ι ≫ SSet.stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun i => if i = 0 then 0 else 1, fun a b h => by
      dsimp only
      split_ifs with ha hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (by simp [*] at h) (Fin.zero_le _)) ha
      · exact le_rfl⟩)

/-- The edge from `0` to `1` of a horn is a section of the retraction onto it. -/
theorem hornInitialEdge_hornEdgeRetraction (n : ℕ) :
    SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) ≫ hornEdgeRetraction n = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine asOrderHom_injective fun l => ?_
  change (if (![0, 1] : Fin 2 → Fin (n + 3)) (SSet.stdSimplex.asOrderHom x l) = 0 then (0 : Fin 2)
    else 1) = SSet.stdSimplex.asOrderHom x l
  generalize SSet.stdSimplex.asOrderHom x l = i
  fin_cases i <;> simp

variable {Z W : SSet.{u}}

/-- The vertices `0` and `1` of a horn lie on its edge between them, and so does every simplex
whose last vertex does. -/
theorem mem_ofSimplex_hornInitialEdge_of_last {n k : ℕ} (b : (Λ[n + 2, 0] : SSet.{u}) _⦋k⦌)
    (h : (SSet.stdSimplex.asOrderHom b.1) (Fin.last k) ≤ (1 : Fin (n + 3))) :
    b ∈ (Subcomplex.ofSimplex (hornInitialEdge.{u} n)).obj (op ⦋k⦌) := by
  let φ : ⦋k⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun l => if SSet.stdSimplex.asOrderHom b.1 l = 0 then 0 else 1, fun i j hij => by
      dsimp only
      split_ifs with hi hj
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (((SSet.stdSimplex.asOrderHom b.1).monotone hij).trans
          (le_of_eq (by assumption))) (Fin.zero_le _)) hi
      · exact le_rfl⟩
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨φ, Subtype.ext (asOrderHom_injective fun l => ?_)⟩
  change (![0, 1] : Fin 2 → Fin (n + 3))
    (if SSet.stdSimplex.asOrderHom b.1 l = 0 then 0 else 1) = SSet.stdSimplex.asOrderHom b.1 l
  split_ifs with hl
  · exact hl.symm
  · exact le_antisymm (Fin.one_le_of_ne_zero hl)
      (((SSet.stdSimplex.asOrderHom b.1).monotone (Fin.le_last l)).trans h)

/-- A horn lifts along a map, extending a given lift of its edge from `0` to `1`, as soon as the
other vertices lift to vertices that are final over the map. -/
theorem exists_lift_horn_of_edge (π : Z ⟶ W) (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ W)
    (a : Δ[1] ⟶ Z) (ha : a ≫ π = SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) ≫ σ₀)
    (z : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ → Z _⦋0⦌) (hz : ∀ v, π.app _ (z v) = σ₀.app _ v)
    (hfin : ∀ v, IsFinalOver π (z v)) :
    ∃ H : (Λ[n + 2, 0] : SSet.{u}) ⟶ Z,
      SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) ≫ H = a ∧ H ≫ π = σ₀ := by
  classical
  let B : SSet.{u} := Λ[n + 2, 0]
  let E : B.Subcomplex := Subcomplex.ofSimplex (hornInitialEdge.{u} n)
  let fE : (E : SSet.{u}) ⟶ Z := E.ι ≫ hornEdgeRetraction n ≫ a
  have hsec : SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) ≫ hornEdgeRetraction n ≫ a = a := by
    rw [← Category.assoc, hornInitialEdge_hornEdgeRetraction, Category.id_comp]
  have hfE : ∀ (d : SimplexCategoryᵒᵖ) (x : B.obj d) (hx : x ∈ E.obj d),
      π.app d (fE.app d ⟨x, hx⟩) = σ₀.app d x := fun d x hx => by
    obtain ⟨φ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    have h : SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) ≫ (hornEdgeRetraction n ≫ a) ≫ π =
        SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) ≫ σ₀ := by
      rw [← Category.assoc, hsec, ha]
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h d)
      (SSet.stdSimplex.objEquiv.symm φ)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
      SSet.yonedaEquiv_symm_app_objEquiv_symm] at h'
    simp only [fE, NatTrans.comp_app, Subfunctor.ι_app]
    exact h'
  obtain ⟨fV, hfV⟩ := exists_hom_vertexSubcomplex (K := B) fun b =>
    if hb : b ∈ E.obj (op ⦋0⦌) then fE.app _ ⟨b, hb⟩ else z b
  have hfV' : ∀ (d : SimplexCategoryᵒᵖ) (x : B _⦋0⦌)
      (h : B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x ∈ (vertexSubcomplex B).obj d),
      fV.app d ⟨B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x, h⟩ =
        Z.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (if hb : x ∈ E.obj (op ⦋0⦌) then fE.app _ ⟨x, hb⟩ else z x) := fun d x h =>
    (NatTrans.naturality_apply fV (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ⟨x, mem_vertexSubcomplex x⟩).trans (congrArg _ (hfV x))
  obtain ⟨f, hfEq, hfVq⟩ := exists_glue E (vertexSubcomplex B) (E ⊔ vertexSubcomplex B) le_rfl fE fV
    fun d x hE hV => by
      obtain ⟨v, hv₀⟩ := exists_eq_map_const ⟨x, hV⟩
      obtain rfl : x = B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v :=
        congrArg Subtype.val hv₀
      have hv : v ∈ E.obj (op ⦋0⦌) := by
        have h := E.map (SimplexCategory.const ⦋0⦌ d.unop 0).op hE
        simp only [Set.mem_preimage] at h
        rwa [← Functor.map_comp_apply, ← op_comp,
          show SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0 = 𝟙 _ from
            Subsingleton.elim _ _, op_id, Functor.map_id_apply] at h
      refine Eq.trans ?_ (hfV' d v hV).symm
      rw [dif_pos hv]
      have h := NatTrans.naturality_apply fE (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨v, hv⟩
      refine Eq.trans ?_ h
      exact congrArg (fE.app d) (Subtype.ext rfl)
  have hA : ∀ b : B _⦋0⦌, b ∈ (E ⊔ vertexSubcomplex B).obj (op ⦋0⦌) := fun b =>
    Or.inr (mem_vertexSubcomplex b)
  obtain ⟨H, hHA, hHπ⟩ := IsFinalOver.exists_extension (π := π) (E ⊔ vertexSubcomplex B) hA f σ₀
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨x, hx⟩
      change π.app d (f.app d ⟨x, hx⟩) = σ₀.app d x
      rcases id hx with hxE | hxV
      · exact (congrArg (π.app d) (hfEq d x hx hxE)).trans (hfE d x hxE)
      · obtain ⟨v, hv₀⟩ := exists_eq_map_const ⟨x, hxV⟩
        obtain rfl : x = B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v :=
          congrArg Subtype.val hv₀
        refine (congrArg (π.app d) ((hfVq d _ hx hxV).trans (hfV' d v hxV))).trans ?_
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply σ₀]
        refine congrArg _ ?_
        split_ifs with hv
        · exact hfE _ v hv
        · exact hz v)
    fun k b _ hb => by
      let v := B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op b
      have hv : v ∉ E.obj (op ⦋0⦌) := fun hv => hb (Or.inl ?_)
      · refine (congrArg (IsFinalOver π) ?_).mpr (hfin v)
        refine (hfVq _ v _ (mem_vertexSubcomplex v)).trans ((hfV v).trans ?_)
        exact dif_neg hv
      · refine mem_ofSimplex_hornInitialEdge_of_last b ?_
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hv
        have h := congrArg (fun w : B _⦋0⦌ => SSet.stdSimplex.asOrderHom w.1 0) hφ
        change (![0, 1] : Fin 2 → Fin (n + 3)) (φ.toOrderHom 0) =
          SSet.stdSimplex.asOrderHom b.1 (Fin.last (k + 1)) at h
        rw [← h]
        generalize φ.toOrderHom 0 = i
        fin_cases i <;> simp
  refine ⟨H, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_, hHπ⟩
  have hx : (SSet.yonedaEquiv.symm (hornInitialEdge.{u} n)).app d x ∈ E.obj d :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SSet.stdSimplex.objEquiv x, rfl⟩
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hHA d) ⟨_, Or.inl hx⟩).trans
    (hfEq d _ (Or.inl hx) hx)).trans ?_
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app hsec d) x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h'
  simp only [fE, NatTrans.comp_app, Subfunctor.ι_app]
  exact h'

/-- A map on a horn extends over the simplex, over a given extension in the base, when the
vertices of its edge from `0` to `1` go to vertices that are initial over the base. -/
theorem exists_extension_horn_of_initial (π : Z ⟶ W) (n : ℕ)
    (H : (Λ[n + 2, 0] : SSet.{u}) ⟶ Z) (τ : Δ[n + 2] ⟶ W) (h : H ≫ π = Λ[n + 2, 0].ι ≫ τ)
    (hinit : ∀ i : Fin 2, IsInitialOver π (H.app _
      ((SSet.yonedaEquiv.symm (hornInitialEdge.{u} n)).app _
        (SSet.stdSimplex.obj₀Equiv.symm i)))) :
    ∃ L : Δ[n + 2] ⟶ Z, Λ[n + 2, 0].ι ≫ L = H ∧ L ≫ π = τ := by
  have hB : ∀ b : (Δ[n + 2] : SSet.{u}) _⦋0⦌,
      b ∈ (Λ[n + 2, 0] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [horn_obj_eq_univ (0 : Fin (n + 3)) 0 (by omega)]
    exact Set.mem_univ _
  refine IsInitialOver.exists_extension (π := π) Λ[n + 2, 0] hB H τ h fun k b _ hb => ?_
  obtain ⟨l, hl⟩ : ∃ l, SSet.stdSimplex.asOrderHom b l = (1 : Fin (n + 3)) := by
    by_contra! hne
    refine hb fun heq => ?_
    have h1 : (1 : Fin (n + 3)) ∈ Set.range (SSet.stdSimplex.asOrderHom b) ∪ {0} :=
      heq ▸ Set.mem_univ _
    rcases h1 with ⟨l, hl⟩ | h10
    · exact hne l hl
    · exact absurd (Set.mem_singleton_iff.1 h10) (Fin.ne_of_gt (Nat.succ_pos 0))
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (![0, 1] : Fin 2 → Fin (n + 3)) i =
      SSet.stdSimplex.asOrderHom b 0 := by
    by_cases h0 : SSet.stdSimplex.asOrderHom b 0 = 0
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, le_antisymm (Fin.one_le_of_ne_zero h0)
        (((SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le l)).trans hl.le)⟩
  refine (congrArg (fun v => IsInitialOver π (H.app _ v)) ?_).mpr (hinit i)
  refine Subtype.ext (asOrderHom_injective fun j => ?_)
  change SSet.stdSimplex.asOrderHom b 0 = (![0, 1] : Fin 2 → Fin (n + 3)) i
  exact hi.symm

namespace relComma

variable {q : C ⟶ S} {p : D ⟶ S} {G : D ⟶ C}

/-- The object map of the comma object, applied to a family. -/
theorem comp_cod_id {T : SSet.{u}} (m : T ⟶ relComma q p G) :
    m ≫ cod (𝟙 _) = cod m := by
  rw [← cod_comp, Category.comp_id]

/-- The identity arrows, as a section of the object map. -/
theorem exists_idArrows (hG : G ≫ q = p) :
    ∃ t : D ⟶ relComma q p G, cod t = 𝟙 D ∧ arrow t = snd _ _ ≫ G :=
  exists_lift (𝟙 D) (snd _ _ ≫ G) (by rw [lift_snd_assoc])
    (by rw [Category.assoc, hG, Category.id_comp])

/-- An arrow that is invertible in `C` is final over the object map. -/
theorem isFinalOver_cod [Quasicategory S] [InnerFibration q] (hG : G ≫ q = p)
    (m : (relComma q p G) _⦋0⦌)
    (hm : Nonempty (Edge.mk' (cylinderEdge (arrow (SSet.yonedaEquiv.symm m))
      (SSet.stdSimplex.obj₀Equiv.symm 0))).InvStruct) :
    IsFinalOver (cod (𝟙 (relComma q p G))) m := by
  intro n σ τ hστ hlast
  rw [comp_cod_id] at hστ
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨H, hHσ, hH₁, hHq⟩ := exists_lift_homotopy_one (p := q)
    (∂Δ[n + 1] : Subcomplex.{u} _) hvert (arrow σ) (τ ≫ G) (snd _ _ ≫ τ ≫ p)
    ((endIncl_one_arrow σ).trans (by rw [hστ, Category.assoc]))
    (by
      rw [arrow_comp_proj, whiskerLeft_snd_assoc, hστ]
      simp only [Category.assoc])
    (by rw [Category.assoc, hG, lift_snd_assoc, Category.id_comp])
    fun k b _ hb => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op b,
          hvert _⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
        have hs : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
        exact le_antisymm (Fin.le_last _)
          (hl.ge.trans ((SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last l)))
      have hm' : SSet.yonedaEquiv.symm m = SSet.const (boundaryVertex n (Fin.last (n + 1))) ≫ σ := by
        rw [const_comp, hlast, SSet.yonedaEquiv_symm_zero]
      rw [hm', arrow_comp, cylinderEdge_whiskerLeft] at hm
      rw [e]
      exact hm
  obtain ⟨l, hld, hla⟩ := exists_lift (q := q) (p := p) (G := G) τ H hH₁ hHq
  refine ⟨l, hom_ext ?_ ?_, ?_⟩
  · rw [cod_comp, hld, hστ]
  · rw [arrow_comp, hla, hHσ]
  · rw [comp_cod_id, hld]

/-- The values of identity arrows are invertible. -/
theorem nonempty_invStruct_idArrows [Quasicategory C] {t : D ⟶ relComma q p G}
    (ht : arrow t = snd _ _ ≫ G) (d : D _⦋0⦌) :
    Nonempty (Edge.mk' (cylinderEdge (arrow (SSet.yonedaEquiv.symm (t.app _ d)))
      (SSet.stdSimplex.obj₀Equiv.symm 0))).InvStruct := by
  have e : cylinderEdge (arrow (SSet.yonedaEquiv.symm (t.app _ d))) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      C.σ 0 (G.app _ d) := by
    rw [SSet.yonedaEquiv_symm_zero, ← const_comp, arrow_comp, cylinderEdge_whiskerLeft, ht,
      cylinderEdge_snd]
    refine congrArg (fun z => C.σ 0 (G.app _ z)) ?_
    change D.map _ d = d
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  exact ⟨(Edge.InvStruct.invStructId (G.app _ d)).ofEq e.symm⟩

/-- A left adjoint of `G` relative to the base, given by a section of the comma object with values
initial over `C`, sends coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_cod_app [Quasicategory S] [Quasicategory C] [InnerFibration q]
    (hG : G ≫ q = p) (s : C ⟶ relComma q p G) (hs : s ≫ src q p G = 𝟙 C)
    (hinit : ∀ c, IsInitialOver (src q p G) (s.app _ c)) {e : C _⦋1⦌}
    (he : IsCoCartesianEdge q e) : IsCoCartesianEdge p ((cod s).app _ e) := by
  intro n σ₀ τ hστ hσ₀e
  obtain ⟨t, htd, hta⟩ := exists_idArrows (q := q) (p := p) (G := G) hG
  have ha : (SSet.yonedaEquiv.symm e ≫ s) ≫ cod (𝟙 (relComma q p G)) =
      SSet.yonedaEquiv.symm (hornInitialEdge.{u} n) ≫ σ₀ := by
    rw [Category.assoc, comp_cod_id, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hσ₀e]
  obtain ⟨H, hHedge, hHd⟩ := exists_lift_horn_of_edge (cod (𝟙 (relComma q p G))) n σ₀
    (SSet.yonedaEquiv.symm e ≫ s) ha (fun v => t.app _ (σ₀.app _ v))
    (fun v => by
      rw [← NatTrans.comp_app_apply, comp_cod_id, htd]
      rfl)
    (fun v => isFinalOver_cod hG _ (nonempty_invStruct_idArrows hta _))
  rw [comp_cod_id] at hHd
  have hH₁ : H ≫ src q p G ≫ q = Λ[n + 2, 0].ι ≫ τ := by
    rw [← Category.assoc, src_comp_proj, hHd, hστ]
  obtain ⟨τC, hτC, hτCq⟩ := he n (H ≫ src q p G) τ (by rw [Category.assoc, hH₁]) (by
    have h := congrArg (fun f => SSet.yonedaEquiv (f ≫ src q p G)) hHedge
    simp only [Category.assoc, hs, Category.comp_id] at h
    rwa [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h)
  obtain ⟨L, hLH, hLsrc⟩ := exists_extension_horn_of_initial (src q p G) n H τC hτC.symm
    fun i => by
      rw [← NatTrans.comp_app_apply, hHedge, NatTrans.comp_app_apply]
      exact hinit _
  refine ⟨cod L, ?_, ?_⟩
  · rw [← cod_comp, hLH, hHd]
  · rw [← src_comp_proj, hLsrc, hτCq]

end relComma

end InfinityCat
