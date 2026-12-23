import Canon.Bridge.Proofs.InfinityCat.Rigid.SquareCoproduct.PairedFunctor
import Canon.Lemmas.InfinityCat.BilinearDomain.Ends
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Values
import Canon.Lemmas.InfinityCat.ModuleCategory.Proofs.UnseenActions
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Basic
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs

/-!
# The members of a pair of modules among presentable infinity-categories

Let `B` be a commutative algebra among presentable infinity-categories and let `X` be an object of
`Mod_B(Pr^L)^⊗` over `⟨2⟩`, read as the pairs of objects of two modules `N` and `M`.  At the two
marked points alone the value of `X` is a product of two presentable infinity-categories.  There the
reading is a product of two equivalences, from the first member to `N` and from the second to `M`:
letting an object of `B` act on the second member does not change the object of `N`, and conversely.

## Main results

* `InfinityCat.PrLTensor.IsReading.exists_members`: the two equivalences.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Edges with the same image in a smaller base give functors that agree after the map to a
fibration over it. -/
theorem IsClassifyingEquivalence.areNaturallyEquivalent_of_map_eq {K L E Y : SSet.{u}}
    [Quasicategory K] {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : E ⟶ K}
    {c : catElements p ⟶ E} (h : IsClassifyingEquivalence p q c) {r : Y ⟶ L}
    (hr : IsCoCartesianFibration r) (g : K ⟶ L) (φ : E ⟶ Y) (hφ : φ ≫ r = q ≫ g)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (φ.app _ e)) {s t : K _⦋0⦌}
    {a b : Edge s t} (hab : a.map g = b.map g) :
    AreNaturallyEquivalent
      ((CatInfty.functor ((Ulift.edgeUp a).map p)).hom ≫ h.value t ≫ fibreMapOver g φ hφ t)
      ((CatInfty.functor ((Ulift.edgeUp b).map p)).hom ≫ h.value t ≫ fibreMapOver g φ hφ t) := by
  have := hr.1
  have : Quasicategory (fibre r (g.app _ t) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨Q, hQ⟩ := hr.exists_isAssociatedFunctor (a.map g)
  have key (e : Edge s t) (he : e.map g = a.map g) : AreNaturallyEquivalent
      ((CatInfty.functor ((Ulift.edgeUp e).map p)).hom ≫ h.value t ≫ fibreMapOver g φ hφ t)
      (h.value s ≫ fibreMapOver g φ hφ s ≫ Q) := by
    obtain ⟨P, hP⟩ := h.1.exists_isAssociatedFunctor e
    have h₁ := (h.areNaturallyEquivalent_value e hP).comp_right (fibreMapOver g φ hφ t)
    have h₂ := (FurtherNotions.areNaturallyEquivalent_comp_fibreMapOver hr g φ hφ hc hP
      (he ▸ hQ)).comp_left (h.value s)
    simp only [Category.assoc] at h₁
    exact h₁.trans h₂
  exact (key a rfl).trans (key b hab.symm).symm

namespace SemiInertFrom

/-- The projection of a pointed set to one point, as a semi-inert map. -/
def onePoint {k : ℕ} (i : Fin k) : SemiInertFrom.{u} k :=
  mk (FinPtd.rho k i) fun a b h h₀ => by
    have e (c : Fin k) : FinPtd.rho k i c = if c = i then some (0 : Fin 1) else none := rfl
    rw [e, e] at h
    rw [e] at h₀
    split_ifs at h h₀ with h₁ h₂
    · exact h₁.trans h₂.symm
    all_goals contradiction

/-- The two marked points to one of them. -/
def toPoint (i : Fin 2) : (marked.{u} (id : Fin 2 → Fin 2)).obj (MarkedFin.of 0) ⟶ onePoint i :=
  homMk (show FinPtd.of.{u} 2 ⟶ FinPtd.of 1 from FinPtd.rho.{u} 2 i)
    (funext fun j => by fin_cases i <;> fin_cases j <;> rfl)

/-- A map that does not send the point to the marked point `i` forgets the point, as far as the
marked point `i` is concerned. -/
theorem map_comp_toPoint (f : MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0) {i : Fin 2}
    (hf : f (0 : Fin 1) ≠ .marked i) :
    ((marked.{u} (id : Fin 2 → Fin 2)).map f ≫ toPoint i).hom.right =
      (show FinPtd.of.{u} 3 ⟶ FinPtd.of 1 from FinPtd.rho.{u} 3 i.succ) := by
  refine funext fun j => ?_
  change (keepMap id f j).bind (FinPtd.rho.{u} 2 i) = FinPtd.rho.{u} 3 i.succ j
  induction j using Fin.addCases (m := 1) (n := 2) with
  | left j =>
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    have h : keepMap id f (Fin.castAdd 2 (0 : Fin 1)) = (f (0 : Fin 1)).map
      (Sum.elim (fun a => Fin.natAdd 0 a) (Fin.castAdd 2)) := Fin.addCases_left _
    rw [h]
    rcases hf' : f (0 : Fin 1) with _ | a | l
    · fin_cases i <;> rfl
    · have : a ≠ i := fun e => hf (hf'.trans (congrArg MarkedPos.marked e))
      fin_cases a <;> fin_cases i <;> first | rfl | exact absurd rfl this
    · exact l.elim0
  | right j =>
    have h : keepMap id f (Fin.natAdd 1 j) = some (Fin.natAdd 0 j) := keepMap_natAdd _ _ _
    rw [h]
    fin_cases i <;> fin_cases j <;> rfl

end SemiInertFrom

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

section Values

variable {k : ℕ} (X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
  (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt k)

/-- The values of an object over `⟨k⟩` at the semi-inert maps out of `⟨k⟩`. -/
abbrev valuesFrom : SSet.uliftFunctor.{u + 1, u}.obj (nerve (SemiInertFrom.{u} k)) ⟶
    PrLTensor.{w, u} :=
  liftedNerveMap (SemiInertOver.changeUniverse _) ≫ commutativeModulesOver.valuesOver X hX

/-- The value at a map of semi-inert maps. -/
theorem valuesFrom_edgeMk {i j : SemiInertFrom.{u} k} (g : i ⟶ j) :
    (valuesFrom X hX).app (op ⦋1⦌) ⟨(nerve.edgeMk g).edge⟩ =
      ((nerve.edgeMk ((SemiInertOver.changeUniverse.{u + 1, u} _).map g)).map
        (commutativeModulesOver.valuesOver X hX)).edge :=
  congrArg ((commutativeModulesOver.valuesOver X hX).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl (by
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm))

end Values

variable (X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
  (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 2)

/-- The edges from the values at the two marked points, with and without a further point, to the
values at one of them: the projections to the members.  A map that lets the further point act on a
member agrees on the other member with forgetting it. -/
theorem exists_memberEdges : ∃ (z : Fin 2 → PrLTensor.{w, u} _⦋0⦌)
    (r : ∀ i, Edge ((valuesFrom X hX).app _
      ⟨(nerveMap (SemiInertFrom.marked id)).app _ (NMarked.pt 0)⟩) (z i))
    (d : ∀ i, Edge ((valuesFrom X hX).app _
      ⟨(nerveMap (SemiInertFrom.marked id)).app _ (NMarked.pt 1)⟩) (z i)),
    (∀ i, IsCoCartesianEdge proj.{w, u} (r i).edge) ∧
    (∀ i, proj.{w, u}.app _ (r i).edge = (NFin.rho.{u + 1} 2 i).edge) ∧
    (∀ i, IsCoCartesianEdge proj.{w, u} (d i).edge) ∧
    (∀ i, proj.{w, u}.app _ (d i).edge = (NFin.rho.{u + 1} 3 i.succ).edge) ∧
    ∀ (f : MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0) (i : Fin 2),
      f (0 : Fin 1) ≠ .marked i → Nonempty (Edge.CompStruct
        ((Ulift.edgeUp ((nerve.edgeMk f).map (nerveMap (SemiInertFrom.marked id)))).map
          (valuesFrom X hX)) (r i) (d i)) := by
  let K := SemiInertFrom.marked.{u} (id : Fin 2 → Fin 2)
  have hv (n : ℕ) : nerveEquiv.symm (K.obj (MarkedFin.of n)) =
      (nerveMap K).app _ (NMarked.pt n) := ComposableArrows.ext₀ rfl
  let a : MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0 := fun _ => .base
  let r (i : Fin 2) : Edge ((nerveMap K).app _ (NMarked.pt 0))
      (nerveEquiv.symm (SemiInertFrom.onePoint.{u} i)) :=
    Edge.mk (nerve.edgeMk (SemiInertFrom.toPoint i)).edge
      ((nerve.edgeMk (SemiInertFrom.toPoint i)).src_eq.trans (hv 0))
      (nerve.edgeMk (SemiInertFrom.toPoint i)).tgt_eq
  let d (i : Fin 2) : Edge ((nerveMap K).app _ (NMarked.pt 1))
      (nerveEquiv.symm (SemiInertFrom.onePoint.{u} i)) :=
    Edge.mk (nerve.edgeMk (K.map a ≫ SemiInertFrom.toPoint i)).edge
      ((nerve.edgeMk (K.map a ≫ SemiInertFrom.toPoint i)).src_eq.trans (hv 1))
      (nerve.edgeMk (K.map a ≫ SemiInertFrom.toPoint i)).tgt_eq
  have ha (i : Fin 2) := SemiInertFrom.map_comp_toPoint.{u} a (i := i) (Option.some_ne_none _).symm
  refine ⟨_, fun i => (Ulift.edgeUp (r i)).map (valuesFrom X hX),
    fun i => (Ulift.edgeUp (d i)).map (valuesFrom X hX), fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun f i hf => ?_⟩
  · refine (congrArg (IsCoCartesianEdge proj.{w, u}) (valuesFrom_edgeMk X hX _)).mpr ?_
    exact commutativeModulesOver.isCoCartesianEdge_valuesOver X _ _ rfl
      (NFin.isInertEdge_rho 2 i)
  · exact (congrArg (proj.{w, u}.app (op ⦋1⦌)) (valuesFrom_edgeMk X hX _)).trans
      (commutativeModulesOver.proj_valuesOver X _ _)
  · refine (congrArg (IsCoCartesianEdge proj.{w, u}) (valuesFrom_edgeMk X hX _)).mpr ?_
    exact commutativeModulesOver.isCoCartesianEdge_valuesOver X _ _ rfl
      ((congrArg (FinPtd.IsInert (m := FinPtd.of 3) (n := FinPtd.of 1)) (ha i)).mpr
        (NFin.isInertEdge_rho 3 i.succ))
  · exact (congrArg (proj.{w, u}.app (op ⦋1⦌)) (valuesFrom_edgeMk X hX _)).trans
      ((commutativeModulesOver.proj_valuesOver X _ _).trans
        (congrArg (fun φ : FinPtd.of.{u + 1} 3 ⟶ FinPtd.of 1 => (nerve.edgeMk φ).edge) (ha i)))
  · obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (K.map f) (SemiInertFrom.toPoint i)
      (K.map a ≫ SemiInertFrom.toPoint i)).2 (SemiInertFrom.hom_ext
        ((SemiInertFrom.map_comp_toPoint f hf).trans (ha i).symm))
    have c' : Edge.CompStruct ((nerve.edgeMk f).map (nerveMap K)) (r i) (d i) :=
      Edge.CompStruct.mk c.simplex (c.d₂.trans (nerveMap_app_mk₁ K f).symm) c.d₀ c.d₁
    exact ⟨(Edge.CompStruct.mk (ULift.up c'.simplex) (congrArg ULift.up c'.d₂)
      (congrArg ULift.up c'.d₀) (congrArg ULift.up c'.d₁) : Edge.CompStruct
        (Ulift.edgeUp ((nerve.edgeMk f).map (nerveMap K))) (Ulift.edgeUp (r i))
          (Ulift.edgeUp (d i))).map (valuesFrom X hX)⟩

variable {X hX} {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {c : catElements (algebraDiagram B) ⟶ V}
  {m : catElements (markedDiagram X hX (id : Fin 2 → Fin 2)) ⟶ modulePairs sN rN sM rM}

/-- **The reading of a pair is a product of two equivalences** at the set of the two marked points
alone. -/
theorem IsReading.exists_members (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) (hXr : IsReading X hX id q c
      (bilinearDomain.toBase sN rN sM rM) (bilinearDomain.toAlgebra sN rN sM rM) m) :
    let C : CatFamily := PresentableFamily.toCatFamily (familyAt (valuesFrom X hX)
      ((nerveMap (SemiInertFrom.marked id)).app _ (NMarked.pt 0)))
    ∃ (e : Fin 2 ≃ Fin C.card) (a : C.member (e 0) ⟶ (fibre sN (NMarked.pt 0) : SSet.{u}))
      (b : C.member (e 1) ⟶ (fibre sM (NMarked.pt 0) : SSet.{u})),
      IsEquivalence a ∧ IsEquivalence b ∧
        AreNaturallyEquivalent (catElements.inclusion (markedDiagram X hX id) (NMarked.pt 0) ≫ m ≫
          bilinearDomain.fstVar sN rN sM rM)
          (piSSetProj (X := C.member) (e 0) ≫ a ≫ (fibre sN (NMarked.pt 0)).ι) ∧
        AreNaturallyEquivalent (catElements.inclusion (markedDiagram X hX id) (NMarked.pt 0) ≫ m ≫
          bilinearDomain.sndVar sN rN sM rM)
          (piSSetProj (X := C.member) (e 1) ≫ b ≫ (fibre sM (NMarked.pt 0)).ι) := by
  obtain ⟨hm, -⟩ := hXr
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have : Quasicategory (fibre sN (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sM (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨z, r, d, hr, hr', hd, hd', hf⟩ := exists_memberEdges X hX
  let K := SemiInertFrom.marked.{u} (id : Fin 2 → Fin 2)
  let a : MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0 := fun _ => .base
  let b (i : Fin 2) : MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0 := fun _ => .marked i
  let E := bilinearDomain.ends sN rN sM rM
  have hE := (hm.isEquivalence_value (NMarked.pt 0)).comp
    (bilinearDomain.isEquivalence_ends hN hM)
  have same (κ : Fin 2 → Option Unit) (i : Fin 2) (hi : κ i = none) :
      (nerve.edgeMk a).map (NMarked.relabel.{u} κ) =
        (nerve.edgeMk (b i)).map (NMarked.relabel κ) := by
    refine Edge.ext ((nerveMap_app_mk₁ _ a).trans (Eq.trans ?_ (nerveMap_app_mk₁ _ (b i)).symm))
    refine congrArg (fun t : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0 =>
      (ComposableArrows.mk₁ t : (NMarked.{u} Unit) _⦋1⦌)) (funext fun _ => ?_)
    change MarkedPos.base = (MarkedPos.marked i).relabel κ
    simp [MarkedPos.relabel, hi]
  have hc := bilinearDomain.isCoCartesianEdge_toBase_iff hN.comp_eq hN.isCoCartesianFibration
    hN.isCoCartesianEdge_map hM
  have hF := hm.areNaturallyEquivalent_of_map_eq hN.isCoCartesianFibration
    (NMarked.relabel NMarked.keepFst) (bilinearDomain.fstVar sN rN sM rM)
    (bilinearDomain.fstVar_comp sN rN sM rM) (fun e he => ((hc e).1 he).1)
    (same NMarked.keepFst 1 (by decide))
  have hG := hm.areNaturallyEquivalent_of_map_eq hM.isCoCartesianFibration
    (NMarked.relabel NMarked.keepSnd) (bilinearDomain.sndVar sN rN sM rM)
    (bilinearDomain.sndVar_comp sN rN sM rM) (fun e he => ((hc e).1 he).2)
    (same NMarked.keepSnd 0 (by decide))
  obtain ⟨e, f, g, hf', hg', h₁, h₂⟩ := exists_isEquivalence_members (N := fibre sN (NMarked.pt 0))
    (M := fibre sM (NMarked.pt 0)) hr hr' hd hd' (fun i => hf a i (Option.some_ne_none _).symm)
    (b := fun i => (Ulift.edgeUp ((nerve.edgeMk (b i)).map (nerveMap K))).map (valuesFrom X hX))
    (fun i j hij => hf (b i) j fun h => hij (Sum.inl.inj (Option.some.inj h)))
    (β := fun i => SemiInertFrom.keepMap id (b i))
    (fun i => (congrArg (proj.{w, u}.app (op ⦋1⦌)) ((congrArg (fun t =>
      (valuesFrom X hX).app (op ⦋1⦌) ⟨t⟩) (nerveMap_app_mk₁ K (b i))).trans
        (valuesFrom_edgeMk X hX (K.map (b i))))).trans
          (commutativeModulesOver.proj_valuesOver X _ _))
    (fun i => by fin_cases i <;> rfl)
    (F := (hm.value (NMarked.pt 0) ≫ E) ≫ fst _ _) (G := (hm.value (NMarked.pt 0) ≫ E) ≫ snd _ _)
    ((congrArg IsEquivalence (lift_comp_fst_snd _)).mpr hE) hF hG
  refine ⟨e, f, g, hf', hg', ?_, ?_⟩
  · refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.assoc _ _ _)).mp
      (h₁.comp_right (fibre sN (NMarked.pt 0)).ι)
    have h := (congrArg (hm.value (NMarked.pt 0) ≫ ·)
      (bilinearDomain.ends_fst_ι sN rN sM rM)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ bilinearDomain.fstVar sN rN sM rM) (hm.value_ι (NMarked.pt 0))))
    exact h
  · refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.assoc _ _ _)).mp
      (h₂.comp_right (fibre sM (NMarked.pt 0)).ι)
    have h := (congrArg (hm.value (NMarked.pt 0) ≫ ·)
      (bilinearDomain.ends_snd_ι sN rN sM rM)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ bilinearDomain.sndVar sN rN sM rM) (hm.value_ι (NMarked.pt 0))))
    exact h

end PrLTensor

end InfinityCat
