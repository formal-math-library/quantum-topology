import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Equations
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.InfinityCat.ElementsOverCone
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.LanglandsSpectral.SL.IncidenceFunctions

/-!
# The incidence over tuples of points of a curve is exhausted by cuts

Locally on the algebra of a tuple of points of a curve, the family of incidences over the points
under it is exhausted by the incidences agreeing with the first entries: the first of these parts
is the image of the section of one entry, and each part and the image of the next section are cut
out in the next part by two functions with nilpotent product.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `LanglandsSpectral.entrySection`: the section of the incidence at an entry.
* `LanglandsSpectral.exists_incidenceCuts`: the exhaustion.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement SSet

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {ι : Type u}

/-- The incidence given by an entry of a tuple. -/
def entryIncidence (l : ι) : tupleFunctor X ι ⟶ incidenceFunctor X ι where
  app R := ↾fun x => ULift.up ⟨(x.down, x.down l), fun t =>
    ⟨l, congrArg (fun f => (specOver.obj R).unop.left.fromSpecResidueField t ≫ f)
      (Category.id_comp _).symm⟩⟩

/-- The section of the incidence at an entry. -/
def entrySection (l : ι) : (tuplesDeRham X ι).points ⟶ (incidenceDeRham X ι).left :=
  (elementsOverMap (animatedAlgebras.reducedPiZero k) (entryIncidence X l)).left

/-- It is a section. -/
theorem entrySection_hom (l : ι) :
    entrySection X l ≫ (incidenceDeRham X ι).hom = 𝟙 _ := by
  change (elementsOverMap _ (entryIncidence X l)).left ≫
    (elementsOverMap _ (incidenceTuple X ι)).left = _
  rw [← Over.comp_left, ← elementsOverMap_comp,
    show entryIncidence X l ≫ incidenceTuple X ι = 𝟙 _ from rfl, elementsOverMap_id]
  rfl

/-- The incidence over tuples is a discrete left fibration. -/
theorem isDiscreteLeftFibration_incidenceDeRham (ι : Type u) :
    IsDiscreteLeftFibration (incidenceDeRham X ι).hom := by
  refine (isDiscreteLeftFibration_nerveElements (animatedAlgebras.reducedPiZero k) _).of_comp
    (s := (incidenceDeRham X ι).hom) ?_
  exact (congrArg IsDiscreteLeftFibration
    (Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι)))).mpr
      (isDiscreteLeftFibration_nerveElements _ _)

/-- The morphism of reduced algebras of an edge is the reduction of its morphism of components. -/
theorem baseHom_reducedPiZero {s s' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge s s') :
    baseHom (animatedAlgebras.reducedPiZero k) e =
      (CommAlgCat.nilradicalReduction k).map (edgeMap (animatedAlgebras.piZero k) e) :=
  homEquiv_map_nerveMap _ (e.map (animatedAlgebras.piZero k))

/-- An element is nilpotent exactly when its image in the reduction is. -/
theorem isNilpotent_map_iff {A B : CommAlgCat.{u} k} (f : A ⟶ B) (a : A) :
    IsNilpotent (f.hom a) ↔ IsNilpotent (((CommAlgCat.nilradicalReduction k).map f).hom
      (Ideal.Quotient.mk (nilradical A) a)) := by
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => IsNilpotent.of_pow (m := n) ?_⟩
  · exact h.map (Ideal.Quotient.mk (nilradical B))
  · exact mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow _ _ n).trans hn))

/-- The reduction of an algebra is reduced. -/
theorem isReduced_reduction (A : CommAlgCat.{u} k) :
    _root_.IsReduced ((CommAlgCat.nilradicalReduction k).obj A) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- The reduction of the algebra of components under a point. -/
def reduceAt {L : SSet.{u + 1}} (q : L ⟶ animatedAlgebras k) (γ : L _⦋0⦌) :
    pointRing (animatedAlgebras.piZero k) q γ ⟶
      baseObject (animatedAlgebras.reducedPiZero k) (q.app _ γ) :=
  (CommAlgCat.toReduction k).app (pointRing (animatedAlgebras.piZero k) q γ)

/-- The reduction is surjective. -/
theorem reduceAt_surjective {L : SSet.{u + 1}} (q : L ⟶ animatedAlgebras k) (γ : L _⦋0⦌) :
    Function.Surjective (reduceAt q γ).hom :=
  Ideal.Quotient.mk_surjective

/-- Nilpotence after an edge is read on the reductions. -/
theorem isNilpotent_pointMap_iff {L : SSet.{u + 1}} (q : L ⟶ animatedAlgebras k) {γ γ' : L _⦋0⦌}
    (E : SSet.Edge γ γ') (A : pointRing (animatedAlgebras.piZero k) q γ) :
    IsNilpotent ((pointMap (animatedAlgebras.piZero k) q E).hom A) ↔
      IsNilpotent ((baseHom (animatedAlgebras.reducedPiZero k) (E.map q)).hom
        ((reduceAt q γ).hom A)) := by
  rw [baseHom_reducedPiZero]
  exact isNilpotent_map_iff (pointMap (animatedAlgebras.piZero k) q E) A

/-- An element is nilpotent exactly when its reduction is. -/
theorem isNilpotent_reduceAt_iff {L : SSet.{u + 1}} (q : L ⟶ animatedAlgebras k) (γ : L _⦋0⦌)
    (A : pointRing (animatedAlgebras.piZero k) q γ) :
    IsNilpotent A ↔ IsNilpotent ((reduceAt q γ).hom A) :=
  ⟨fun h => h.map (reduceAt q γ).hom, fun ⟨n, hn⟩ => IsNilpotent.of_pow (m := n)
    (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow _ _ n).trans hn)))⟩

/-- The reduced algebras are reduced. -/
theorem isReduced_baseObject (s : (animatedAlgebras k) _⦋0⦌) :
    _root_.IsReduced (baseObject (B := CommAlgCat.{u} k) (animatedAlgebras.reducedPiZero k) s) :=
  isReduced_reduction (baseObject (animatedAlgebras.piZero k) s)

variable {X}

/-- The point of an incidence over an element of tuples lies over the tuple. -/
theorem elementsOverVertex_incidence {s : (animatedAlgebras k) _⦋0⦌}
    (a : (incidenceFunctor X ι).obj (baseObject (animatedAlgebras.reducedPiZero k) s)) :
    (incidenceDeRham X ι).hom.app _ (elementsOverVertex _ _ s a) =
      elementsOverVertex (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) s
        ((incidenceTuple X ι).app _ a) :=
  elementsOverMap_mk (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι) s a

/-- An edge of elements maps the element at its source to that at its target. -/
theorem map_baseHom_eq_of_edge {B : Type (u + 1)} [Category.{u} B] {S L : SSet.{u + 1}}
    {r : S ⟶ nerve B} {F : B ⥤ Type (u + 1)} {q : L ⟶ S} {h : L ⟶ (nerveElements r F).left}
    (hq : h ≫ (nerveElements r F).hom = q) {y y' : L _⦋0⦌}
    {a : F.obj (baseObject r (q.app _ y))} {a' : F.obj (baseObject r (q.app _ y'))}
    (ha : h.app _ y = elementsOverVertex r F _ a) (ha' : h.app _ y' = elementsOverVertex r F _ a')
    (e : SSet.Edge y y') : F.map (baseHom r (e.map q)) a = a' :=
  map_eq_of_elementsOver_edge r F (e.map q) (h.app _ e.edge)
    (by rw [← NatTrans.comp_app_apply, hq]; rfl)
    (by rw [vertexOf_app, vertexOf_zero_one, e.src_eq, ha])
    (by rw [vertexOf_app, vertexOf_edge_one, e.tgt_eq, ha'])

variable {K Z : SSet.{u + 1}} {l : K ⟶ (tuplesDeRham X ι).points}
  {g : Z ⟶ (incidenceDeRham X ι).left} {z : Z ⟶ K}

/-- The incidence at a point of a family lies over the algebra of the point. -/
theorem exists_eq_elementsOverVertex_incidence (w : g ≫ (incidenceDeRham X ι).hom = z ≫ l)
    (γ : Z _⦋0⦌) : ∃ a, g.app _ γ = elementsOverVertex (animatedAlgebras.reducedPiZero k)
      (incidenceFunctor X ι) ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ) a := by
  refine exists_eq_elementsOverVertex _ _ _ ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show g ≫ (nerveElements
    (animatedAlgebras.reducedPiZero k) (incidenceFunctor X ι)).hom =
      z ≫ l ≫ (tuplesDeRham X ι).proj from ?_) (op ⦋0⦌)) γ)
  rw [← Category.assoc z l, ← w, Category.assoc]
  exact congrArg (g ≫ ·) (Over.w (elementsOverMap _ (incidenceTuple X ι))).symm

/-- The tuple of the incidence at a point is the tuple under the point. -/
theorem incidenceTuple_eq (w : g ≫ (incidenceDeRham X ι).hom = z ≫ l) {γ : Z _⦋0⦌} {a b}
    (ha : g.app _ γ = elementsOverVertex (animatedAlgebras.reducedPiZero k)
      (incidenceFunctor X ι) ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ) a)
    (hb : l.app _ (z.app _ γ) = elementsOverVertex (animatedAlgebras.reducedPiZero k)
      (tupleFunctor X ι) ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ) b) :
    (incidenceTuple X ι).app _ a = b := by
  refine elementsOverVertex_injective _ _ _ ((elementsOverVertex_incidence a).symm.trans ?_)
  refine ((congrArg _ ha.symm).trans ?_).trans hb
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) γ

/-- The functions at every point cut out agreement with the entries. -/
def HasCuts (g : Z ⟶ (incidenceDeRham X ι).left) (l : K ⟶ (tuplesDeRham X ι).points)
    (z : Z ⟶ K) : Prop :=
  ∀ (γ : Z _⦋0⦌) (a : (incidenceFunctor X ι).obj (baseObject (animatedAlgebras.reducedPiZero k)
      ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ))),
    g.app _ γ = elementsOverVertex _ _ _ a →
      ∃ d : ι → ↥(baseObject (animatedAlgebras.reducedPiZero k)
          ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ)),
        ∀ (i : ι) (R : CommAlgCat.{u} k) [_root_.IsReduced R] (ψ : _ ⟶ R),
          Agrees ((incidenceFunctor X ι).map ψ a) i ↔ ψ.hom (d i) = 0

/-- A point is in the image of the section of an entry exactly when it agrees with it. -/
theorem mem_range_sectionAt_iff (sq : IsPullback g z (incidenceDeRham X ι).hom l) (i : ι)
    {s : K ⟶ Z} (hsg : s ≫ g = l ≫ entrySection X i) (hsz : s ≫ z = 𝟙 K) {γ : Z _⦋0⦌} {a}
    (ha : g.app _ γ = elementsOverVertex (animatedAlgebras.reducedPiZero k)
      (incidenceFunctor X ι) ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ) a) :
    γ ∈ Set.range (s.app (op ⦋0⦌)) ↔ Agrees a i := by
  obtain ⟨b, hb⟩ := exists_eq_elementsOverVertex (animatedAlgebras.reducedPiZero k)
    (tupleFunctor X ι) (l.app _ (z.app _ γ))
    (rfl : _ = (z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ)
  have hab := incidenceTuple_eq sq.w ha hb
  have key : g.app _ (s.app _ (z.app _ γ)) =
      elementsOverVertex _ (incidenceFunctor X ι) _ ((entryIncidence X i).app _ b) := by
    rw [← NatTrans.comp_app_apply, hsg, NatTrans.comp_app_apply, hb]
    exact elementsOverMap_mk _ (entryIncidence X i) _ _
  have hz : z.app _ (s.app _ (z.app _ γ)) = z.app _ γ := by
    rw [← NatTrans.comp_app_apply, hsz]; rfl
  constructor
  · rintro ⟨y, rfl⟩
    have hy : z.app _ (s.app _ y) = y := by
      rw [← NatTrans.comp_app_apply, hsz]; rfl
    rw [hy] at key
    rw [elementsOverVertex_injective _ _ _ (ha.symm.trans key)]
    rfl
  · intro hag
    refine ⟨z.app _ γ, (Types.isPullback_iff _ _ _ _).1
      (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) |>.2.1 _ _ ⟨?_, hz⟩⟩
    refine key.trans (Eq.trans (congrArg _ ?_) ha.symm)
    rw [← hab]
    exact congrArg ULift.up (Subtype.ext (Prod.ext rfl hag.symm))

/-- Agreement after an edge is the nilpotence of the image of a lift of the product. -/
theorem agreesAmong_iff_isNilpotent_pointMap {q : Z ⟶ animatedAlgebras k}
    (hq : g ≫ (nerveElements (animatedAlgebras.reducedPiZero k) (incidenceFunctor X ι)).hom = q)
    {γ γ' : Z _⦋0⦌}
    {a : (incidenceFunctor X ι).obj (baseObject (animatedAlgebras.reducedPiZero k) (q.app _ γ))}
    {a' : (incidenceFunctor X ι).obj (baseObject (animatedAlgebras.reducedPiZero k) (q.app _ γ'))}
    (ha : g.app _ γ = elementsOverVertex _ _ _ a) (ha' : g.app _ γ' = elementsOverVertex _ _ _ a')
    {d : ι → ↥(baseObject (animatedAlgebras.reducedPiZero k) (q.app _ γ))}
    (hd : ∀ (i : ι) (R : CommAlgCat.{u} k) [_root_.IsReduced R] (ψ : _ ⟶ R),
      Agrees ((incidenceFunctor X ι).map ψ a) i ↔ ψ.hom (d i) = 0)
    (S : Finset ι) {A : pointRing (animatedAlgebras.piZero k) q γ}
    (hA : (reduceAt q γ).hom A = ∏ i ∈ S, d i) (E : SSet.Edge γ γ') :
    AgreesAmong (S : Set ι) a' ↔
      IsNilpotent ((pointMap (animatedAlgebras.piZero k) q E).hom A) := by
  rw [← map_baseHom_eq_of_edge hq ha ha' E, isNilpotent_pointMap_iff, hA]
  exact agreesAmong_map_iff hd S _

/-- The section of the pulled back incidence at an entry. -/
theorem exists_sectionAtEntry (sq : IsPullback g z (incidenceDeRham X ι).hom l) (hd : HasCuts g l z)
    (i : ι) : ∃ s : K ⟶ Z, s ≫ z = 𝟙 K ∧ leftFibrations s ∧
      ∀ (γ : Z _⦋0⦌) (a), g.app _ γ = elementsOverVertex (animatedAlgebras.reducedPiZero k)
        (incidenceFunctor X ι) ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ) a →
        (γ ∈ Set.range (s.app (op ⦋0⦌)) ↔ AgreesAmong {i} a) := by
  let s := sq.lift (l ≫ entrySection X i) (𝟙 K)
    (by rw [Category.assoc, entrySection_hom, Category.id_comp, Category.comp_id])
  have hsz : s ≫ z = 𝟙 K := sq.lift_snd _ _ _
  refine ⟨s, hsz, (((isDiscreteLeftFibration_incidenceDeRham X ι).of_isPullback sq).of_comp
    (s := s) (by rw [hsz]; exact fun n y y₀ hy => ⟨y, ⟨rfl, hy.symm⟩, fun y' h => h.1⟩)
    ).leftFibrations, fun γ a ha => ?_⟩
  obtain ⟨d, hd⟩ := hd γ a ha
  have := isReduced_baseObject ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ)
  exact (mem_range_sectionAt_iff sq i (sq.lift_fst _ _ _) hsz ha).trans
    (agrees_iff_agreesAmong_singleton hd i)

/-- **Agreement with the first entries exhausts the incidence by cuts.** -/
theorem exists_exhaustion [Finite ι] [Nonempty ι] [IsSeparated X.hom]
    (sq : IsPullback g z (incidenceDeRham X ι).hom l) (hd : HasCuts g l z) :
    ∃ (m : ℕ) (Q : ℕ → Set (Z _⦋0⦌)),
      (∃ s : K ⟶ Z, s ≫ z = 𝟙 K ∧ leftFibrations s ∧ Q 0 = Set.range (s.app (op ⦋0⦌))) ∧
      Q m = Set.univ ∧ (∀ i γ γ', SSet.Edge γ γ' → γ ∈ Q i → γ' ∈ Q i) ∧
      ∀ i, i < m → Q i ⊆ Q (i + 1) ∧ ∃ s : K ⟶ Z, s ≫ z = 𝟙 K ∧ leftFibrations s ∧
        (∀ y, s.app _ y ∈ Q (i + 1)) ∧ ∀ γ ∈ Q (i + 1),
          ∃ a b : pointRing (animatedAlgebras.piZero k) (z ≫ l ≫ (tuplesDeRham X ι).proj) γ,
            IsNilpotent (a * b) ∧ ∀ γ' (e : SSet.Edge γ γ'),
              (γ' ∈ Q i ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k)
                (z ≫ l ≫ (tuplesDeRham X ι).proj) e).hom a)) ∧
              (γ' ∈ Set.range (s.app _) ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k)
                (z ≫ l ≫ (tuplesDeRham X ι).proj) e).hom b)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hq : g ≫ (nerveElements (animatedAlgebras.reducedPiZero k) (incidenceFunctor X ι)).hom =
      z ≫ l ≫ (tuplesDeRham X ι).proj :=
    (congrArg (g ≫ ·) (Over.w (elementsOverMap _ (incidenceTuple X ι))).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesDeRham X ι).proj) sq.w).trans
        (Category.assoc _ _ _)))
  choose sec hsz hsl hrange using exists_sectionAtEntry sq hd
  choose a ha using exists_eq_elementsOverVertex_incidence sq.w
  choose d hd using fun γ => hd γ (a γ) (ha γ)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let o := Fintype.equivFinOfCardEq hm
  let below : ℕ → Finset ι := fun i => Finset.univ.filter fun v => (o v : ℕ) ≤ i
  refine ⟨m, fun i => {γ | AgreesAmong (below i : Set ι) (a γ)},
    ⟨sec (o.symm 0), hsz _, hsl _, ?_⟩, ?_, fun i γ γ' E hγ => ?_, fun i hi => ?_⟩
  · have : (below 0 : Set ι) = {o.symm 0} := Set.ext fun v => by
      rw [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_singleton_iff, Equiv.eq_symm_apply,
        Fin.ext_iff, Fin.val_zero, Nat.le_zero]
      exact and_iff_right (Finset.mem_univ v)
    refine Set.ext fun γ => Iff.trans ?_ (hrange _ γ _ (ha γ)).symm
    exact Iff.of_eq (congrArg (AgreesAmong · (a γ)) this)
  · refine Set.eq_univ_of_forall fun γ => (agreesAmong_univ (a γ)).mono fun v _ => ?_
    simpa [below] using Nat.lt_succ_iff.1 (o v).isLt
  · change AgreesAmong _ (a γ')
    rw [← map_baseHom_eq_of_edge hq (ha γ) (ha γ') E]
    exact AgreesAmong.map hγ _
  let v₁ := o.symm ⟨i + 1, by omega⟩
  refine ⟨fun γ hγ => AgreesAmong.mono (fun v hv => ?_) hγ, sec v₁, hsz _, hsl _, fun y => ?_,
    fun γ hγ => ?_⟩
  · simp [below] at hv ⊢; omega
  · refine AgreesAmong.mono (fun v hv => ?_) ((hrange _ _ _ (ha _)).1 ⟨y, rfl⟩)
    obtain rfl := hv
    simp [below, v₁]
  obtain ⟨A, hA⟩ := reduceAt_surjective (z ≫ l ≫ (tuplesDeRham X ι).proj) γ
    (∏ v ∈ below i, d γ v)
  obtain ⟨B, hB⟩ := reduceAt_surjective (z ≫ l ≫ (tuplesDeRham X ι).proj) γ
    (∏ v ∈ ({v₁} : Finset ι), d γ v)
  refine ⟨A, B, ?_, fun γ' E =>
    ⟨agreesAmong_iff_isNilpotent_pointMap hq (ha γ) (ha γ') (hd γ) _ hA E,
      (hrange _ _ _ (ha γ')).trans ?_⟩⟩
  · have hins : below (i + 1) = insert v₁ (below i) := by
      ext v
      simp [below, v₁, Equiv.eq_symm_apply, Fin.ext_iff]
      omega
    have hv₁ : v₁ ∉ below i := by simp [below, v₁]
    have hnil := (agreesAmong_iff (hd γ) (below (i + 1))).1 hγ
    rw [hins, Finset.prod_insert hv₁] at hnil
    refine (isNilpotent_reduceAt_iff _ γ (A * B)).2 ?_
    rw [map_mul, hA, hB, Finset.prod_singleton, mul_comm]
    exact hnil
  · rw [← Finset.coe_singleton]
    exact agreesAmong_iff_isNilpotent_pointMap hq (ha γ) (ha γ') (hd γ) _ hB E

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {ι : Type u} [Finite ι] [Nonempty ι]

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [Finite ι] [Nonempty ι] in
/-- Cuts for the tuple at a vertex give cuts under it after inverting the element. -/
theorem hasCuts_of_isUnit {K Z : SSet.{u + 1}} {l : K ⟶ (tuplesDeRham X ι).points}
    {g : Z ⟶ (incidenceDeRham X ι).left} {z : Z ⟶ K}
    (sq : IsPullback g z (incidenceDeRham X ι).hom l) {t : (tuplesDeRham X ι).points _⦋0⦌}
    {x₀ : (tupleFunctor X ι).obj (baseObject (animatedAlgebras.reducedPiZero k)
      ((tuplesDeRham X ι).proj.app _ t))}
    (hx₀ : t = elementsOverVertex (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι)
      ((tuplesDeRham X ι).proj.app _ t) x₀)
    {x : K _⦋0⦌} (hx : IsStronglyInitial x) (e : SSet.Edge t (l.app _ x))
    {s : ↥(baseObject (animatedAlgebras.reducedPiZero k) ((tuplesDeRham X ι).proj.app _ t))}
    (hs : IsUnit ((baseHom (animatedAlgebras.reducedPiZero k)
      (e.map (tuplesDeRham X ι).proj)).hom s))
    (hcut : ∀ (R : CommAlgCat.{u} k) [_root_.IsReduced R] (φ : _ ⟶ R), IsUnit (φ.hom s) →
      ∀ p : (incidenceFunctor X ι).obj R,
        (incidenceTuple X ι).app R p = (tupleFunctor X ι).map φ x₀ →
        ∃ d : ι → R, ∀ (i : ι) (R' : CommAlgCat.{u} k) [_root_.IsReduced R'] (ψ : R ⟶ R'),
          Agrees ((incidenceFunctor X ι).map ψ p) i ↔ ψ.hom (d i) = 0) :
    HasCuts g l z := fun γ a ha => by
  obtain ⟨ey⟩ := hx.nonempty_edge (z.app _ γ)
  obtain ⟨b, hb⟩ := exists_eq_elementsOverVertex (animatedAlgebras.reducedPiZero k)
    (tupleFunctor X ι) (l.app _ (z.app _ γ))
    (rfl : _ = (z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ)
  obtain ⟨b', hb'⟩ := exists_eq_elementsOverVertex (animatedAlgebras.reducedPiZero k)
    (tupleFunctor X ι) (l.app _ x)
    (rfl : _ = (l ≫ (tuplesDeRham X ι).proj).app _ x)
  refine @hcut (baseObject (animatedAlgebras.reducedPiZero k)
      ((z ≫ l ≫ (tuplesDeRham X ι).proj).app _ γ)) (isReduced_baseObject _)
    (baseHom (animatedAlgebras.reducedPiZero k) (e.map (tuplesDeRham X ι).proj) ≫
      baseHom (animatedAlgebras.reducedPiZero k) (ey.map (l ≫ (tuplesDeRham X ι).proj)))
    (by rw [CommAlgCat.hom_comp, AlgHom.comp_apply]; exact hs.map _) a ?_
  have h₁ := map_baseHom_eq_of_edge (L := (tuplesDeRham X ι).points) (h := 𝟙 _)
    (q := (tuplesDeRham X ι).proj) (Category.id_comp _) hx₀ hb' e
  have h₂ := map_baseHom_eq_of_edge (h := l) (q := l ≫ (tuplesDeRham X ι).proj) rfl hb' hb ey
  rw [incidenceTuple_eq sq.w ha hb, Functor.map_comp_apply, h₁]
  exact h₂.symm

/-- **The incidence over tuples of points of a curve is exhausted by cuts**, locally on the
algebras of the tuples. -/
theorem exists_incidenceCuts (t : (tuplesDeRham X ι).points _⦋0⦌) :
    ∃ (n : ℕ) (r c : Fin (n + 1) →
        pointRing (animatedAlgebras.piZero k) (tuplesDeRham X ι).proj t),
      ∑ j, c j * r j = 1 ∧
      ∀ (j : Fin (n + 1)) (t' : (tuplesDeRham X ι).points _⦋0⦌) (e : SSet.Edge t t'),
        IsLocalisationAt (animatedAlgebras.piZero k) (e.map (tuplesDeRham X ι).proj) (r j) →
      ∀ (K : SSet.{u + 1}) (l : K ⟶ (tuplesDeRham X ι).points),
        ∀ (x : K _⦋0⦌), IsStronglyInitial x → l.app _ x = t' →
      ∀ (Z : SSet.{u + 1}) (g : Z ⟶ (incidenceDeRham X ι).left) (z : Z ⟶ K),
        IsPullback g z (incidenceDeRham X ι).hom l →
      ∃ (m : ℕ) (Q : ℕ → Set (Z _⦋0⦌)),
        (∃ s : K ⟶ Z, s ≫ z = 𝟙 K ∧ leftFibrations s ∧ Q 0 = Set.range (s.app (op ⦋0⦌))) ∧
        Q m = Set.univ ∧ (∀ i γ γ', SSet.Edge γ γ' → γ ∈ Q i → γ' ∈ Q i) ∧
        ∀ i, i < m → Q i ⊆ Q (i + 1) ∧ ∃ s : K ⟶ Z, s ≫ z = 𝟙 K ∧ leftFibrations s ∧
          (∀ y, s.app _ y ∈ Q (i + 1)) ∧ ∀ γ ∈ Q (i + 1),
            ∃ a b : pointRing (animatedAlgebras.piZero k) (z ≫ l ≫ (tuplesDeRham X ι).proj) γ,
              IsNilpotent (a * b) ∧ ∀ γ' (e : SSet.Edge γ γ'),
                (γ' ∈ Q i ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k)
                  (z ≫ l ≫ (tuplesDeRham X ι).proj) e).hom a)) ∧
                (γ' ∈ Set.range (s.app _) ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k)
                  (z ≫ l ≫ (tuplesDeRham X ι).proj) e).hom b)) := by
  let π := animatedAlgebras.piZero k
  let r₀ := animatedAlgebras.reducedPiZero k
  let τ := (tuplesDeRham X ι).proj
  obtain ⟨x₀, hx₀⟩ := exists_eq_elementsOverVertex r₀ (tupleFunctor X ι) t
    (rfl : (nerveElements r₀ (tupleFunctor X ι)).hom.app _ t = τ.app _ t)
  obtain ⟨n, s, c, hsum, hcut⟩ := exists_cuts_tuple x₀
  let A : CommAlgCat.{u} k := pointRing π τ t
  choose r hr using fun j => (Ideal.Quotient.mk_surjective : Function.Surjective
    (Ideal.Quotient.mk (nilradical A))) (s j)
  choose c' hc' using fun j => (Ideal.Quotient.mk_surjective : Function.Surjective
    (Ideal.Quotient.mk (nilradical A))) (c j)
  obtain ⟨w, hw⟩ : IsUnit (∑ j, c' j * r j) := by
    have h : Ideal.Quotient.mk (nilradical A) (∑ j, c' j * r j - 1) = 0 := by
      rw [map_sub, map_one, map_sum, sub_eq_zero]
      simp only [map_mul, hr, hc']
      exact hsum
    simpa using (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)).isUnit_add_one
  refine ⟨n, r, fun j => (↑w⁻¹ : A) * c' j, ?_, fun j t' e hloc K l x hx hlx Z g z sq => ?_⟩
  · simp only [mul_assoc]
    rw [← Finset.mul_sum, ← hw]
    exact Units.inv_mul w
  subst hlx
  refine exists_exhaustion sq (hasCuts_of_isUnit sq hx₀ hx e ?_ (hcut j))
  rw [baseHom_reducedPiZero, ← hr j]
  exact hloc.isUnit.map (Ideal.Quotient.mk _)

end LanglandsSpectral

end
