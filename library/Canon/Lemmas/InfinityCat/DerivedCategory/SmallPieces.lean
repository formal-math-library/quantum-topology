import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.CoconeDesc
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.ArrowConstruction
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.CoconeMaps
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Transport
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# A universal apex is the colimit of the apexes on the pieces of the shape

Let the simplicial subsets `L j`, indexed by a directed preorder, cover the shape of a diagram of
chain complexes.  Universal apexes of the restricted diagrams form a diagram of complexes, and a
universal apex of the whole diagram is its colimit.

## Main definitions and results

* `InfinityCat.DGNerve.TopCocone.vertexLeg`: the leg, out of the first vertex of the diagram.
* `InfinityCat.SmallPieces.pieceFunctor`, `InfinityCat.SmallPieces.pieceCocone`
* `InfinityCat.SmallPieces.nonempty_isColimit_pieceCocone`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve

namespace DGNerve.TopCocone

variable {A : Type u} [Category.{v} A] [Abelian A] {K K' : SSet.{max u v}}
  {q : K ⟶ dgNerve ℤ (ChainComplex A ℤ)} {T V : ChainComplex A ℤ}

/-- The first vertex of a simplex of a cocone is that of the diagram. -/
theorem obj_zero (c : TopCocone q T) {a : ℕ} (κ : K _⦋a⦌) :
    (c.simplex κ).obj 0 = (q.app (op ⦋a⦌) κ).obj 0 :=
  congrFun (congrArg Simplex.obj (c.map_castSucc κ)) 0

/-- The leg at a simplex, out of the first vertex of the diagram. -/
def vertexLeg (c : TopCocone q T) {a : ℕ} (κ : K _⦋a⦌) :
    (hom (k := ℤ) ((q.app (op ⦋a⦌) κ).obj 0) T).X (a : ℤ) :=
  castHom (c.obj_zero κ) rfl rfl (c.leg κ)

/-- The leg at a simplex read out of the first vertex corresponds to the leg. -/
theorem vertexLeg_heq (c : TopCocone q T) {a : ℕ} (κ : K _⦋a⦌) :
    HEq (c.vertexLeg κ) (c.leg κ) :=
  castHom_heq _ _ _ _

/-- The legs of degenerate simplices vanish. -/
theorem vertexLeg_eq_zero (c : TopCocone q T) {a : ℕ} {κ : K _⦋a⦌} (hκ : κ ∈ K.degenerate a) :
    c.vertexLeg κ = 0 := by
  obtain _ | a := a
  · simp [SSet.degenerate_zero] at hκ
  rw [SSet.degenerate_eq_iUnion_range_σ] at hκ
  obtain ⟨i, l, rfl⟩ : ∃ i : Fin (a + 1), ∃ l, K.σ i l = κ := by simpa using hκ
  have h : c.simplex (K.σ i l) = (c.simplex l).map (extendLast (SimplexCategory.σ i).toOrderHom) :=
    (c.map_extendLast (SimplexCategory.σ i).toOrderHom l).symm
  have hns : ¬ IsStrictChain (extendLast (SimplexCategory.σ i).toOrderHom 0)
      (extendLast (SimplexCategory.σ i).toOrderHom (Fin.last (a + 1 + 1)))
      (extendLast (SimplexCategory.σ i).toOrderHom ∘ midChain (a + 1)) := fun hs =>
    Nat.not_succ_le_self a (DGNerve.IsStrictChain.length_le hs)
  refine eq_of_heq ((vertexLeg_heq c _).trans ((Simplex.valueAt_heq _ _ _ _).trans
    ((Simplex.rawValue_heq h rfl rfl rfl fun _ => rfl).trans
      ((heq_of_eq (Simplex.rawValue_map _ _ (isChain_midChain _))).trans ?_))))
  refine (heq_of_eq ((c.simplex l).valueAt_eq_zero rfl rfl (.inr (Nat.succ_ne_zero a)) hns)).trans
    (zero_heq ?_ ?_ rfl)
  · exact (congrFun (congrArg Simplex.obj h) 0).symm.trans (c.obj_zero _)
  · exact (congrFun (congrArg Simplex.obj h) _).symm.trans (c.last _)

end DGNerve.TopCocone

namespace SmallPieces

variable {A : Type u} [Category.{v} A] [Abelian A] {M N P Q : ChainComplex A ℤ}

/-- Composing an element with a chain map. -/
def post {a : ℤ} (φ : reindexUp A N ⟶ reindexUp A P) (z : (hom (k := ℤ) M N).X a) :
    (hom (k := ℤ) M P).X a :=
  comp (k := ℤ) 0 a a (zero_add _) (Cochain.ofHom φ : Cochain _ _ 0) z

/-- Composing with two chain maps. -/
theorem post_comp {a : ℤ} (φ : reindexUp A N ⟶ reindexUp A P)
    (ψ : reindexUp A P ⟶ reindexUp A Q) (z : (hom (k := ℤ) M N).X a) :
    post (φ ≫ ψ) z = post ψ (post φ z) := by
  let z' : Cochain (reindexUp A M) (reindexUp A N) (-a) := z
  show z'.comp (Cochain.ofHom (φ ≫ ψ)) (add_zero (-a)) =
    (z'.comp (Cochain.ofHom φ) (add_zero (-a))).comp (Cochain.ofHom ψ) (add_zero (-a))
  rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain]

/-- Composing with the identity. -/
theorem post_id {a : ℤ} (z : (hom (k := ℤ) M N).X a) : post (𝟙 (reindexUp A N)) z = z :=
  EnrichedDGCategory.id_comp a z

variable {K : SSet.{max u v}} {q : K ⟶ dgNerve ℤ (ChainComplex A ℤ)} {T V : ChainComplex A ℤ}
  {c : TopCocone q T}

/-- Morphisms with the same composites with the legs read out of the first vertices have the same
composites with the legs. -/
theorem comp_leg_ext {φ ψ : (hom (k := ℤ) T V).X 0} {a : ℕ} {κ : K _⦋a⦌}
    (h : comp (k := ℤ) 0 a a (zero_add _) φ (c.vertexLeg κ) =
      comp (k := ℤ) 0 a a (zero_add _) ψ (c.vertexLeg κ)) :
    comp (k := ℤ) 0 a a (zero_add _) φ (c.leg κ) =
      comp (k := ℤ) 0 a a (zero_add _) ψ (c.leg κ) :=
  eq_of_heq ((comp_heq (c.obj_zero κ) rfl rfl rfl rfl (zero_add _) (zero_add _) HEq.rfl
    (c.vertexLeg_heq κ).symm).trans ((heq_of_eq h).trans
      (comp_heq (c.obj_zero κ) rfl rfl rfl rfl (zero_add _) (zero_add _) HEq.rfl
        (c.vertexLeg_heq κ).symm).symm))

/-- Chain maps out of a universal apex agreeing on the legs are equal. -/
theorem hom_ext (hc : c.IsUniversal Set.univ) {φ ψ : reindexUp A T ⟶ reindexUp A V}
    (h : ∀ (a : ℕ) (κ : K _⦋a⦌), post φ (c.vertexLeg κ) = post ψ (c.vertexLeg κ)) : φ = ψ :=
  hc.chainMap_ext (Set.mem_univ V) fun a κ => comp_leg_ext (h a κ)

/-- A cocone gives a chain map out of a universal apex. -/
theorem exists_map (hc : c.IsUniversal Set.univ) (c' : TopCocone q V) :
    ∃ φ : reindexUp A T ⟶ reindexUp A V,
      ∀ (a : ℕ) (κ : K _⦋a⦌), post φ (c.vertexLeg κ) = c'.vertexLeg κ := by
  obtain ⟨φ, hφ⟩ := hc.exists_desc (Set.mem_univ V) c'
  exact ⟨φ, fun a κ => eq_of_heq
    ((comp_heq (c.obj_zero κ).symm rfl rfl rfl rfl _ _ HEq.rfl (c.vertexLeg_heq κ)).trans
      ((hφ a κ).trans (c'.vertexLeg_heq κ).symm))⟩

variable {J : Type w} [Preorder J] {L : J → K.Subcomplex} (hL : Monotone L)
  {TL : J → ChainComplex A ℤ} {cL : ∀ j, TopCocone ((L j).ι ≫ q) (TL j)}
  (hcL : ∀ j, (cL j).IsUniversal Set.univ)

/-- The map between the apexes of two pieces. -/
def pieceMap {j j' : J} (h : j ≤ j') : reindexUp A (TL j) ⟶ reindexUp A (TL j') :=
  (exists_map (hcL j) ((cL j').restrict (Subcomplex.homOfLE (hL h)) :
    TopCocone ((L j).ι ≫ q) (TL j'))).choose

/-- The map between the apexes of two pieces on the legs. -/
theorem post_pieceMap {j j' : J} (h : j ≤ j') {a : ℕ} (x : (L j : SSet.{max u v}) _⦋a⦌) :
    post (pieceMap hL hcL h) ((cL j).vertexLeg x) = (cL j').vertexLeg ⟨x.1, hL h _ x.2⟩ :=
  (exists_map (hcL j) ((cL j').restrict (Subcomplex.homOfLE (hL h)) :
    TopCocone ((L j).ι ≫ q) (TL j'))).choose_spec a x

/-- The apexes of the pieces. -/
def pieceFunctor : J ⥤ CochainComplex A ℤ where
  obj j := reindexUp A (TL j)
  map h := pieceMap hL hcL (leOfHom h)
  map_id j := hom_ext (hcL j) fun _ x => (post_pieceMap hL hcL _ x).trans (post_id _).symm
  map_comp {i _ _} f g := hom_ext (hcL i) fun _ x =>
    (post_pieceMap hL hcL (leOfHom (f ≫ g)) x).trans ((post_comp _ _ _).trans
      ((congrArg (post _) (post_pieceMap hL hcL (leOfHom f) x)).trans
        (post_pieceMap hL hcL (leOfHom g) ⟨x.1, hL (leOfHom f) _ x.2⟩))).symm

variable (c) in
/-- The map from the apex of a piece to the whole. -/
def pieceIncl (j : J) : reindexUp A (TL j) ⟶ reindexUp A T :=
  (exists_map (hcL j) (c.restrict (L j).ι)).choose

variable (c) in
omit [Preorder J] in
/-- The map from the apex of a piece to the whole on the legs. -/
theorem post_pieceIncl (j : J) {a : ℕ} (x : (L j : SSet.{max u v}) _⦋a⦌) :
    post (pieceIncl c hcL j) ((cL j).vertexLeg x) = c.vertexLeg x.1 :=
  (exists_map (hcL j) (c.restrict (L j).ι)).choose_spec a x

variable (c) in
/-- The apexes of the pieces mapping to that of the whole. -/
def pieceCocone : Cocone (pieceFunctor hL hcL) where
  pt := reindexUp A T
  ι :=
    { app := fun j => pieceIncl c hcL j
      naturality := fun i j f => Eq.trans (hom_ext (hcL i) fun _ x =>
        (post_comp (pieceMap hL hcL (leOfHom f)) (pieceIncl c hcL j) _).trans
          ((congrArg (post _) (post_pieceMap hL hcL (leOfHom f) x)).trans
            ((post_pieceIncl c hcL j ⟨x.1, hL (leOfHom f) _ x.2⟩).trans
              (post_pieceIncl c hcL i x).symm))) (Category.comp_id (pieceIncl c hcL i)).symm }

variable [IsDirectedOrder J] [Limits.HasColimitsOfShape J A]

/-- **A universal apex is the colimit of the apexes of the pieces.** -/
theorem nonempty_isColimit_pieceCocone (hc : c.IsUniversal Set.univ)
    (hcover : ∀ (a : ℕ) (κ : K _⦋a⦌), ∃ j, κ ∈ (L j).obj (op ⦋a⦌)) :
    Nonempty (IsColimit (pieceCocone c hL hcL)) := by
  let e := ChainComplex.cochainComplexEquivalence A
  let Z := colimit (pieceFunctor hL hcL)
  let ε : reindexUp A (e.inverse.obj Z) ≅ Z := e.counitIso.app Z
  let ι' (j : J) : reindexUp A (TL j) ⟶ reindexUp A (e.inverse.obj Z) :=
    colimit.ι (pieceFunctor hL hcL) j ≫ ε.inv
  have hι' : ∀ {i j : J} (h : i ≤ j), pieceMap hL hcL h ≫ ι' j = ι' i := fun {i j} h =>
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ε.inv) (colimit.w (pieceFunctor hL hcL) (homOfLE h)))
  choose j₀ hj₀ using hcover
  let val (a : ℕ) (κ : K _⦋a⦌) :
      (hom (k := ℤ) ((q.app (op ⦋a⦌) κ).obj 0) (e.inverse.obj Z)).X (a : ℤ) :=
    post (ι' (j₀ a κ)) ((cL (j₀ a κ)).vertexLeg ⟨κ, hj₀ a κ⟩)
  have hval : ∀ (a : ℕ) (j : J) (x : (L j : SSet.{max u v}) _⦋a⦌),
      post (ι' j) ((cL j).vertexLeg x) = val a x.1 := fun a j x => by
    obtain ⟨l, hl, hl'⟩ := directed_of (· ≤ ·) j (j₀ a x.1)
    refine Eq.trans (b := post (ι' l) ((cL l).vertexLeg ⟨x.1, hL hl _ x.2⟩)) ?_ ?_
    · exact (congrArg (fun φ => post φ ((cL j).vertexLeg x)) (hι' hl)).symm.trans
        ((post_comp _ _ _).trans (congrArg (post (ι' l)) (post_pieceMap hL hcL hl x)))
    · exact ((congrArg (fun φ => post φ ((cL (j₀ a x.1)).vertexLeg ⟨x.1, hj₀ a x.1⟩))
        (hι' hl')).symm.trans ((post_comp _ _ _).trans
          (congrArg (post (ι' l)) (post_pieceMap hL hcL hl' ⟨x.1, hj₀ a x.1⟩)))).symm
  have hdeg : ∀ (a : ℕ) (κ : K _⦋a⦌), κ ∈ K.degenerate a →
      castHom (c.obj_zero κ).symm rfl (by omega : (a : ℤ) = ((0 + a : ℕ) : ℤ)) (val a κ) = 0 := by
    intro a κ hκ
    have : (⟨κ, hj₀ a κ⟩ : (L (j₀ a κ) : SSet.{max u v}) _⦋a⦌) ∈
        (L (j₀ a κ) : SSet.{max u v}).degenerate a :=
      (Subcomplex.mem_degenerate_iff _ _).2 hκ
    exact (congrArg (fun z => castHom (k := ℤ) (c.obj_zero κ).symm rfl _ (post (ι' (j₀ a κ)) z))
      ((cL (j₀ a κ)).vertexLeg_eq_zero this)).trans
        ((congrArg (castHom (k := ℤ) (c.obj_zero κ).symm rfl _) (map_zero _)).trans (map_zero _))
  obtain ⟨ψ, hψ⟩ := hc.exists_comp_eq (Set.mem_univ (e.inverse.obj Z)) 0
    (fun a κ => castHom (c.obj_zero κ).symm rfl (by omega) (val a κ)) hdeg
  have hψ' : ∀ (a : ℕ) (κ : K _⦋a⦌),
      comp (k := ℤ) 0 a a (zero_add _) ψ (c.vertexLeg κ) = val a κ := fun a κ => eq_of_heq
    ((comp_heq (c.obj_zero κ).symm rfl rfl rfl rfl _ (by simp) HEq.rfl (c.vertexLeg_heq κ)).trans
      ((heq_of_eq (hψ a κ)).trans (castHom_heq _ _ _ _)))
  let Φ : reindexUp A (e.inverse.obj Z) ⟶ reindexUp A T :=
    ε.hom ≫ colimit.desc _ (pieceCocone c hL hcL)
  have hΦ : ∀ j, ι' j ≫ Φ = pieceIncl c hcL j := fun j =>
    ((Category.assoc _ _ _).trans (congrArg (colimit.ι (pieceFunctor hL hcL) j ≫ ·)
      (Iso.inv_hom_id_assoc ε _))).trans (colimit.ι_desc _ _)
  -- the morphism of degree zero is inverse to the chain map
  have h₁ : comp (k := ℤ) 0 0 0 (add_zero _) (Cochain.ofHom Φ : Cochain _ _ 0) ψ =
      (Cochain.ofHom (𝟙 (reindexUp A T)) : Cochain _ _ 0) := by
    refine hc.eq_of_heq_leg (Set.mem_univ _) fun a κ => comp_leg_ext ?_
    refine (EnrichedDGCategory.assoc (k := ℤ) 0 0 (a : ℤ) 0 (a : ℤ) (a : ℤ) (add_zero 0)
      (zero_add _) (zero_add _) (zero_add _) _ ψ (c.vertexLeg κ)).trans ?_
    rw [hψ']
    exact ((post_comp _ _ _).symm.trans ((congrArg (fun φ => post φ _) (hΦ (j₀ a κ))).trans
      (post_pieceIncl c hcL (j₀ a κ) ⟨κ, hj₀ a κ⟩))).trans (post_id (c.vertexLeg κ)).symm
  have h₂ : ∀ (j : J),
      comp (k := ℤ) 0 0 0 (add_zero _) ψ
          (Cochain.ofHom (pieceIncl c hcL j) : Cochain _ _ 0) =
        (Cochain.ofHom (ι' j) : Cochain _ _ 0) := fun j => by
    refine (hcL j).eq_of_heq_leg (Set.mem_univ _) fun a x => comp_leg_ext ?_
    refine (EnrichedDGCategory.assoc (k := ℤ) 0 0 (a : ℤ) 0 (a : ℤ) (a : ℤ) (add_zero 0)
      (zero_add _) (zero_add _) (zero_add _) ψ _ ((cL j).vertexLeg x)).trans ?_
    exact (congrArg (comp (k := ℤ) 0 a a (zero_add _) ψ) (post_pieceIncl c hcL j x)).trans
      ((hψ' a x.1).trans (hval a j x).symm)
  let ψc : Cochain (reindexUp A T) (reindexUp A (e.inverse.obj Z)) 0 := ψ
  have hiso : ∀ p, IsIso (Φ.f p) := fun p => by
    refine ⟨ψc.v p p (add_zero p), ?_, ?_⟩
    · refine (cancel_epi (ε.inv.f p)).1 ?_
      refine (isColimitOfPreserves (HomologicalComplex.eval A _ p)
        (colimit.isColimit (pieceFunctor hL hcL))).hom_ext fun j => ?_
      show (colimit.ι (pieceFunctor hL hcL) j).f p ≫ ε.inv.f p ≫ Φ.f p ≫ ψc.v p p _ =
        (colimit.ι (pieceFunctor hL hcL) j).f p ≫ ε.inv.f p ≫ 𝟙 _
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Category.comp_id]
      have h := congrArg (fun z : Cochain (reindexUp A (TL j)) (reindexUp A (e.inverse.obj Z)) 0 =>
        z.v p p (add_zero p)) (h₂ j)
      refine Eq.trans ?_ (h.trans (Cochain.ofHom_v _ p))
      show _ = (Cochain.comp (Cochain.ofHom (pieceIncl c hcL j)) ψc (zero_add 0)).v p p (add_zero p)
      rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, ← hΦ j]
      rfl
    · have h := congrArg (fun z : Cochain (reindexUp A T) (reindexUp A T) 0 =>
        z.v p p (add_zero p)) h₁
      refine Eq.trans ?_ (h.trans (Cochain.ofHom_v _ p))
      show _ = (Cochain.comp ψc (Cochain.ofHom Φ) (zero_add 0)).v p p (add_zero p)
      rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  have h₃ : IsIso (ε.hom ≫ colimit.desc (pieceFunctor hL hcL) (pieceCocone c hL hcL)) :=
    HomologicalComplex.Hom.isIso_of_components Φ
  have h₄ : IsIso ((colimit.isColimit (pieceFunctor hL hcL)).desc (pieceCocone c hL hcL)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ ε.hom _ inferInstance h₃
  exact ⟨IsColimit.ofPointIso (colimit.isColimit (pieceFunctor hL hcL))⟩

end SmallPieces

end InfinityCat
