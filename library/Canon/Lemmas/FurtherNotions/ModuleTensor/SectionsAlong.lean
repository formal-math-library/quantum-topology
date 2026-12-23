import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.FurtherNotions.ModuleTensor.CartesianTransport
import Canon.Lemmas.SatakeTheory.Tori.Lift.SectionFamily
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Sections along a Cartesian fibration form a coCartesian fibration

Let `t : T ⟶ S` be a Cartesian fibration of quasicategories and `p : E ⟶ T` a coCartesian
fibration.  The sections of `p` over the fibres of `t` form a coCartesian fibration over `S`, and an
edge that sends `t`-Cartesian edges to `p`-coCartesian ones is coCartesian.  The library has this
for a fibred category `t`, where a lift can be chosen on chains of arrows; here a section over a
horn is extended by moving one vertex of the base along Cartesian edges.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13.

## Main definitions and results

* `FurtherNotions.SectionsAlong.exists_extension`: extension of values over a horn.
* `FurtherNotions.SectionsAlong.innerFibration_proj`
* `FurtherNotions.SectionsAlong.IsTransport`, `FurtherNotions.SectionsAlong.IsTransport.isCoCartesianEdge`
* `FurtherNotions.SectionsAlong.exists_isTransport`
* `FurtherNotions.SectionsAlong.isCoCartesianFibration_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions.SectionsAlong

open SatakeTheory SatakeTheory.SectionFamily

variable {S T E : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {n : ℕ}

/-- The opposite of a Cartesian fibration is a coCartesian one. -/
theorem isCoCartesianFibration_op_of_isCartesianFibration (ht : IsCartesianFibration t) :
    IsCoCartesianFibration (opFunctor.map t) := by
  have := ht.1
  refine ⟨SSet.JoyalHorn.innerFibration_op, fun x f hf => ?_⟩
  obtain ⟨e, h₀, h₁, h₂⟩ := ht.2 (opObjEquiv x) (opObjEquiv f)
    ((congrArg opObjEquiv (op_δ S 1 (opObjEquiv f))).symm.trans (congrArg opObjEquiv hf))
  exact ⟨opObjEquiv.symm e, (op_δ T 1 e).trans (congrArg opObjEquiv.symm h₀),
    congrArg opObjEquiv.symm h₁, h₂⟩

/-- The first entries of the pairs over a simplex `c` of the base and the map `t`. -/
noncomputable def place (c : Δ[n] ⟶ S) (t : T ⟶ S) : (matchedPairs c t : SSet.{u}) ⟶ Δ[n] :=
  (matchedPairs c t).ι ≫ fst _ _

/-- The last entries of the pairs. -/
noncomputable def point (c : Δ[n] ⟶ S) (t : T ⟶ S) : (matchedPairs c t : SSet.{u}) ⟶ T :=
  (matchedPairs c t).ι ≫ snd _ _

theorem place_comp (c : Δ[n] ⟶ S) (t : T ⟶ S) : place c t ≫ c = point c t ≫ t :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2

/-- Maps to the pairs with the same entries are equal. -/
theorem pairs_hom_ext {c : Δ[n] ⟶ S} {K : SSet.{u}} {f g : K ⟶ (matchedPairs c t : SSet.{u})}
    (h₁ : f ≫ place c t = g ≫ place c t) (h₂ : f ≫ point c t = g ≫ point c t) : f = g :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) z))

/-- Two maps with the same image in the base form a map to the pairs. -/
theorem exists_pairs {c : Δ[n] ⟶ S} {K : SSet.{u}} (f : K ⟶ Δ[n]) (g : K ⟶ T)
    (h : f ≫ c = g ≫ t) :
    ∃ R : K ⟶ (matchedPairs c t : SSet.{u}), R ≫ place c t = f ∧ R ≫ point c t = g := by
  refine ⟨Subcomplex.lift (CartesianMonoidalCategory.lift f g) ?_, rfl, rfl⟩
  rintro d _ ⟨z, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) z

/-- The homotopy of the places that moves the vertex after `i` back to `i`. -/
noncomputable def pulling (c : Δ[n + 1] ⟶ S) (t : T ⟶ S) (i : Fin (n + 1)) :
    (matchedPairs c t : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] :=
  lift (snd _ _) (fst _ _ ≫ place c t) ≫ hornRetraction i

/-- The homotopy ends at the places themselves. -/
theorem ι₁_pulling (c : Δ[n + 1] ⟶ S) (i : Fin (n + 1)) : ι₁ ≫ pulling c t i = place c t := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
    SSet.stdSimplex.ext _ _ fun a => ?_
  change (if (1 : Fin 2) = 0 ∧ stdSimplex.asOrderHom ((place c t).app d z) a = i.succ
    then i.castSucc else stdSimplex.asOrderHom ((place c t).app d z) a) = _
  exact if_neg fun hc => absurd hc.1 (by decide)

/-- The pairs whose place misses a vertex. -/
def awayFrom (c : Δ[n + 1] ⟶ S) (t : T ⟶ S) (i : Fin (n + 1)) :
    (matchedPairs c t : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.1.1 l ≠ i.succ}
  map _ := fun _ hx _ => hx _

/-- Pairs that miss the moving vertex do not move. -/
theorem ι_pulling (c : Δ[n + 1] ⟶ S) (i : Fin (n + 1)) :
    (awayFrom c t i).ι ▷ Δ[1] ≫ pulling c t i =
      (fst _ _ ≫ (awayFrom c t i).ι) ≫ place c t := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
    SSet.stdSimplex.ext _ _ fun a => ?_
  change (if _ ∧ _ then _ else _) = _
  exact if_neg fun hc => z.1.2 a hc.2

/-- **Pulling back.**  The pairs follow the homotopy of the places along Cartesian edges, and those
that miss the moving vertex stay. -/
theorem exists_pull [Quasicategory S] (ht : IsCoCartesianFibration (opFunctor.map t))
    (c : Δ[n + 1] ⟶ S) (i : Fin (n + 1)) :
    ∃ R : (matchedPairs c t : SSet.{u}) ⊗ Δ[1] ⟶ matchedPairs c t,
      R ≫ place c t = pulling c t i ∧ ι₁ ≫ R = 𝟙 _ ∧
      (awayFrom c t i).ι ▷ Δ[1] ≫ R = fst _ _ ≫ (awayFrom c t i).ι ∧
      ∀ k : (matchedPairs c t : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (opFunctor.map t)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ R ≫ point c t))) := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨G, hG, hGA, hG₁, hGc⟩ := exists_cartesian_transport_of_mono ht (awayFrom c t i).ι
    (point c t) (pulling c t i ≫ c) ((fst _ _ ≫ (awayFrom c t i).ι) ≫ point c t)
    (by rw [← Category.assoc, ι₁_pulling, place_comp])
    (by rw [← Category.assoc _ _ c, ι_pulling, Category.assoc _ _ t, Category.assoc _ _ c,
      place_comp])
    (by rw [← Category.assoc, ← Category.assoc, ι₁_fst, Category.id_comp])
    (fun k => by
      rw [Category.assoc (fst _ _), component_fst_comp]
      let y := ((awayFrom c t i).ι ≫ point c t).app _ k
      have h := isCoCartesianEdge_σ ht.1 (opObjEquiv.symm y)
      rw [op_σ] at h
      exact h)
  obtain ⟨R, h₁, h₂⟩ := exists_pairs (pulling c t i) G hG.symm
  refine ⟨R, h₁, pairs_hom_ext ?_ ?_, pairs_hom_ext ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, h₁, ι₁_pulling, Category.id_comp]
  · rw [Category.assoc, h₂, hG₁, Category.id_comp]
  · rw [Category.assoc, h₁, ι_pulling]
  · rw [Category.assoc, h₂, hGA]
  · rw [h₂]
    exact hGc k

/-- The pairs whose place lies in a simplicial subset. -/
noncomputable def placedIn (c : Δ[n] ⟶ S) (t : T ⟶ S) (L : (Δ[n] : SSet.{u}).Subcomplex) :
    (matchedPairs c t : SSet.{u}).Subcomplex :=
  L.preimage (place c t)

/-- A map with places in `L` goes to the pairs placed in `L`. -/
theorem exists_placedIn {c : Δ[n] ⟶ S} {L : (Δ[n] : SSet.{u}).Subcomplex} {K : SSet.{u}}
    (f : K ⟶ (matchedPairs c t : SSet.{u}))
    (h : ∀ (d) (z : K.obj d), (f ≫ place c t).app d z ∈ L.obj d) :
    ∃ g : K ⟶ (placedIn c t L : SSet.{u}), g ≫ (placedIn c t L).ι = f :=
  ⟨Subcomplex.lift f (by rintro d _ ⟨z, rfl⟩; exact h d z), rfl⟩

/-- The homotopy keeps the places in the horn. -/
theorem pulling_mem_horn (c : Δ[n + 1] ⟶ S) (t : T ⟶ S) (i : Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (z : (matchedPairs c t : SSet.{u}).obj d) (e : (Δ[1] : SSet.{u}).obj d)
    (h : (place c t).app d z ∈ (Λ[n + 1, i.castSucc] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d) :
    (pulling c t i).app d (z, e) ∈
      (Λ[n + 1, i.castSucc] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at h ⊢
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists] at hj ⊢
  refine ⟨fun a => ?_, hj.2⟩
  change (if stdSimplex.asOrderHom e a = 0 ∧
    stdSimplex.asOrderHom ((place c t).app d z) a = i.succ then i.castSucc else
      stdSimplex.asOrderHom ((place c t).app d z) a) ≠ j
  split_ifs
  exacts [fun e => hj.2 e.symm, hj.1 a]

/-- At the start of the homotopy all places lie in the horn. -/
theorem ι₀_pulling_mem_horn (c : Δ[n + 1] ⟶ S) (t : T ⟶ S) (i : Fin (n + 1))
    {d : SimplexCategoryᵒᵖ} (z : (matchedPairs c t : SSet.{u}).obj d) :
    (ι₀ ≫ pulling c t i).app d z ∈
      (Λ[n + 1, i.castSucc] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  refine ⟨i.succ, ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
  refine ⟨fun a => ?_, (Fin.castSucc_lt_succ).ne'⟩
  change (if (0 : Fin 2) = 0 ∧ stdSimplex.asOrderHom ((place c t).app d z) a = i.succ
    then i.castSucc else stdSimplex.asOrderHom ((place c t).app d z) a) ≠ i.succ
  split_ifs with hc
  exacts [(Fin.castSucc_lt_succ).ne, fun e => hc ⟨rfl, e⟩]

/-- All vertices lie in the horn. -/
theorem vertex_placedIn (c : Δ[n + 2] ⟶ S) (t : T ⟶ S) (i : Fin (n + 3))
    (z : (matchedPairs c t : SSet.{u}) _⦋0⦌) : z ∈ (placedIn c t Λ[n + 2, i]).obj (op ⦋0⦌) := by
  change (place c t).app _ z ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
  simp [horn_obj_zero]

/-- The first vertex of a simplex outside the horn is at the moving vertex only if it is the
first one. -/
theorem eq_zero_of_notMem_horn (i : Fin (n + 2)) {m : ℕ} (x : (Δ[n + 2] : SSet.{u}) _⦋m⦌)
    (hx : x ∉ (Λ[n + 2, i.castSucc] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋m⦌))
    (h : stdSimplex.asOrderHom x 0 = i.succ) : i = 0 := by
  rw [mem_horn_iff, not_not] at hx
  by_contra hi
  rcases Set.eq_univ_iff_forall.1 hx 0 with ⟨l, hl⟩ | h0
  · have h' := (stdSimplex.asOrderHom x).monotone (Fin.zero_le l)
    rw [h, hl] at h'
    exact absurd h' (by simp)
  · exact hi (Fin.castSucc_injective _ ((Set.mem_singleton_iff.1 h0).symm.trans
      (Fin.castSucc_zero).symm))

/-- **Extension over a horn.**  Values given over a horn with an inner or first missing face extend
to the whole simplex; for the first face the edges over the initial edge of the horn that are
Cartesian must have coCartesian values. -/
theorem exists_extension [Quasicategory S] [Quasicategory T]
    (ht : IsCoCartesianFibration (opFunctor.map t)) (hp : InnerFibration p)
    (c : Δ[n + 2] ⟶ S) (i : Fin (n + 2))
    (F : (placedIn c t Λ[n + 2, i.castSucc] : SSet.{u}) ⟶ E)
    (hF : F ≫ p = (placedIn c t Λ[n + 2, i.castSucc]).ι ≫ point c t)
    (hF₀ : i = 0 → ∀ z : (placedIn c t Λ[n + 2, i.castSucc] : SSet.{u}) _⦋1⦌,
      (place c t).app _ z.1 = (hornInitialEdge n).1 →
      IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm ((point c t).app _ z.1)) →
        IsCoCartesianEdge p (F.app _ z)) :
    ∃ G : (matchedPairs c t : SSet.{u}) ⟶ E, (placedIn c t Λ[n + 2, i.castSucc]).ι ≫ G = F ∧
      G ≫ p = point c t := by
  obtain ⟨R, hR, hR₁, hRA, hRc⟩ := exists_pull ht c i
  let A := placedIn c t Λ[n + 2, i.castSucc]
  obtain ⟨w₀, hw₀⟩ := exists_placedIn (L := Λ[n + 2, i.castSucc]) (ι₀ ≫ R) fun d z => by
    rw [Category.assoc, hR]
    exact ι₀_pulling_mem_horn c t i z
  obtain ⟨g₀, hg₀⟩ := exists_placedIn (L := Λ[n + 2, i.castSucc]) (A.ι ▷ Δ[1] ≫ R) fun d z => by
    rw [Category.assoc, hR]
    exact pulling_mem_horn c t i z.1.1 z.2 z.1.2
  have h₀ : ι₀ ≫ g₀ = A.ι ≫ w₀ := by
    rw [← cancel_mono A.ι, Category.assoc, Category.assoc, hg₀, hw₀, ι₀_comp_assoc]
  have h₁ : ι₁ ≫ g₀ = 𝟙 _ := by
    rw [← cancel_mono A.ι, Category.assoc, hg₀, ι₁_comp_assoc, hR₁, Category.comp_id,
      Category.id_comp]
  have hcomp : ∀ k : (A : SSet.{u}) _⦋0⦌,
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g₀)).1 =
        SSet.yonedaEquiv (lift (SSet.const k.1) (𝟙 Δ[1]) ≫ R) := fun k =>
    congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ (matchedPairs c t : SSet.{u}) =>
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) hg₀
  have hedge : ∀ {m : ℕ} (b : (matchedPairs c t : SSet.{u}) _⦋m + 1⦌),
      b ∉ A.obj (op ⦋m + 1⦌) → ∀ h, IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const (Y := (A : SSet.{u})) ⟨(matchedPairs c t : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, h⟩) (𝟙 Δ[1]) ≫ g₀ ≫ F)) := by
    intro m b hbA h
    let k : (A : SSet.{u}) _⦋0⦌ :=
      ⟨(matchedPairs c t : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, h⟩
    let z := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g₀)
    change IsCoCartesianEdge p (F.app _ z)
    by_cases hk : stdSimplex.asOrderHom ((place c t).app _ b) 0 = i.succ
    · have hi := eq_zero_of_notMem_horn i _ hbA hk
      refine hF₀ hi z ?_ ((congrArg (fun y => IsCoCartesianEdge (opFunctor.map t)
        (opObjEquiv.symm ((point c t).app _ y))) (hcomp k)).mpr (hRc k.1))
      have h' : (place c t).app _ z.1 =
          SSet.yonedaEquiv (lift (SSet.const k.1) (𝟙 Δ[1]) ≫ pulling c t i) := by
        rw [hcomp, ← hR]
        rfl
      rw [h']
      refine SSet.stdSimplex.ext _ _ fun a => ?_
      change (if stdSimplex.asOrderHom (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) a = 0 ∧
        stdSimplex.asOrderHom ((place c t).app _ b) 0 = i.succ then i.castSucc else
          stdSimplex.asOrderHom ((place c t).app _ b) 0) = _
      subst hi
      fin_cases a
      · exact if_pos ⟨rfl, hk⟩
      · exact (if_neg fun h => absurd h.1 (by decide)).trans hk
    · have hz : z = (A : SSet.{u}).σ 0 k := by
        refine Subtype.ext ((hcomp k).trans ?_)
        let k' : (awayFrom c t i : SSet.{u}) _⦋0⦌ := ⟨k.1, fun _ => hk⟩
        have h' := congrArg (fun φ : (awayFrom c t i : SSet.{u}) ⊗ Δ[1] ⟶
          (matchedPairs c t : SSet.{u}) =>
            SSet.yonedaEquiv (lift (SSet.const k') (𝟙 Δ[1]) ≫ φ)) hRA
        exact h'.trans (component_fst_comp _ k')
      rw [hz, σ_naturality_apply]
      exact isCoCartesianEdge_σ hp _
  obtain ⟨l, hl, -, hlp⟩ := exists_lift_homotopy_zero (p := p) A (vertex_placedIn c t _)
    (lift (snd _ _) (fst _ _) ≫ g₀ ≫ F) (w₀ ≫ F) (lift (snd _ _) (fst _ _) ≫ R ≫ point c t)
    (by
      rw [comp_lift_assoc, lift_snd, lift_fst]
      exact (reassoc_of% h₀) F)
    (by
      rw [Category.assoc, Category.assoc, hF, reassoc_of% hg₀]
      rfl)
    (by
      rw [comp_lift_assoc, lift_snd, lift_fst, Category.assoc, hF, reassoc_of% hw₀]
      rfl)
    (fun m b hb hbA => by
      rw [comp_lift_assoc, lift_snd, lift_fst]
      exact hedge b hbA _)
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_⟩
  · have h := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫= hl
    rw [comp_lift_assoc, lift_snd, lift_fst] at h
    refine Eq.trans ?_ (h.trans (((reassoc_of% h₁) F).trans (Category.id_comp F)))
    rw [lift_whiskerLeft_assoc, ← Category.assoc, comp_lift, comp_const]
    rfl
  · rw [Category.assoc, hlp, comp_lift_assoc, lift_snd, lift_fst]
    exact (reassoc_of% hR₁) _

section Horn

variable {c : Δ[n] ⟶ S} {L : (Δ[n] : SSet.{u}).Subcomplex}
  {f : (L : SSet.{u}) ⟶ sectionFamily t p} (hf : f ≫ proj t p = L.ι ≫ c)

/-- The pairs placed in `L` lie over `L`. -/
noncomputable def toPart (c : Δ[n] ⟶ S) (t : T ⟶ S) (L : (Δ[n] : SSet.{u}).Subcomplex) :
    (placedIn c t L : SSet.{u}) ⟶ (L : SSet.{u}) :=
  Subcomplex.lift ((placedIn c t L).ι ≫ place c t) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2)

include hf in
/-- The part of the simplex lies over the base. -/
theorem toPart_comp : (toPart c t L ≫ f) ≫ proj t p = ((placedIn c t L).ι ≫ point c t) ≫ t := by
  rw [Category.assoc, hf, Category.assoc, ← place_comp]
  rfl

/-- The values of a part of a simplex of the family of sections. -/
noncomputable def partValue : (placedIn c t L : SSet.{u}) ⟶ E :=
  valueMap (toPart c t L ≫ f) ((placedIn c t L).ι ≫ point c t) (toPart_comp hf)

/-- The values lie over the points. -/
theorem partValue_comp : partValue hf ≫ p = (placedIn c t L).ι ≫ point c t :=
  valueMap_comp _ _ _

/-- A simplex with the values of a part extends it. -/
theorem ι_comp_lift_of_values {G : (matchedPairs c t : SSet.{u}) ⟶ E} (hG : G ≫ p = point c t)
    (hGL : (placedIn c t L).ι ≫ G = partValue hf) : L.ι ≫ SectionFamily.lift G hG = f :=
  ι_comp_lift L f hf fun {k} z hz y h _ => ConcreteCategory.congr_hom (NatTrans.congr_app hGL k)
    (⟨⟨(z, y), h⟩, hz⟩ : (placedIn c t L : SSet.{u}).obj k)

end Horn

variable [Quasicategory S] [Quasicategory T]

/-- Over an inner fibration the family of sections along a Cartesian fibration is an inner
fibration. -/
theorem innerFibration_proj (ht : IsCoCartesianFibration (opFunctor.map t))
    (hp : InnerFibration p) : InnerFibration (proj t p) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  refine ⟨fun {f c} sq => ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hn)
  obtain ⟨G, hG, hGp⟩ := exists_extension ht hp c i (partValue sq.w) (partValue_comp sq.w)
    fun hi => absurd h0 (by simp [hi])
  exact ⟨⟨⟨_, ι_comp_lift_of_values sq.w hGp hG, lift_proj _ _⟩⟩⟩

/-- An edge of the family of sections is a *transport* if it sends Cartesian edges to coCartesian
ones. -/
def IsTransport (e : (sectionFamily t p) _⦋1⦌) : Prop :=
  ∀ (y : T _⦋1⦌) (h : t.app _ y = (proj t p).app _ e),
    IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm y) → IsCoCartesianEdge p (eval e y h)

/-- **Transports are coCartesian.** -/
theorem IsTransport.isCoCartesianEdge (ht : IsCoCartesianFibration (opFunctor.map t))
    (hp : InnerFibration p) {e : (sectionFamily t p) _⦋1⦌} (he : IsTransport e) :
    IsCoCartesianEdge (proj t p) e := by
  intro n σ₀ c h hσ₀
  obtain ⟨G, hG, hGp⟩ := exists_extension (i := 0) ht hp c (partValue h) (partValue_comp h)
    fun _ z hz hzc => by
      have e₁ : (toPart c t Λ[n + 2, 0]).app _ z = hornInitialEdge n := Subtype.ext hz
      have h₁ := app_eq_of_comp_eq (toPart_comp h) z
      have e₂ := (congrArg (σ₀.app _) e₁).trans hσ₀
      exact (congrArg (IsCoCartesianEdge p) (eval_congr e₂ rfl h₁
        (h₁.trans (congrArg ((proj t p).app _) e₂)))).mpr (he _ _ hzc)
  exact ⟨_, ι_comp_lift_of_values h hGp hG, lift_proj _ _⟩

omit [Quasicategory S] in
/-- A Cartesian edge over a degenerate one is invertible. -/
theorem nonempty_invStruct_of_cartesian (ht : InnerFibration (opFunctor.map t)) {g : T _⦋1⦌}
    (hg : IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm g)) {s : S _⦋0⦌}
    (h : t.app _ g = S.σ 0 s) : Nonempty (Edge.mk' g).InvStruct := by
  obtain ⟨I⟩ := hg.invStruct_of_degenerate (s := opObjEquiv.symm s) (by
    rw [op_σ]
    exact congrArg opObjEquiv.symm h)
  exact (isInvertibleEdge_iff_edge (Edge.mk' g)).1 ((isInvertibleEdge_opEdge_iff (Edge.mk' g)).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (opObjEquiv.symm g)) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩))

/-- The values of a section over a vertex carry an invertible edge to a coCartesian one. -/
theorem isCoCartesianEdge_eval_degenerate [InnerFibration t] (hp : InnerFibration p)
    (x : (sectionFamily t p) _⦋0⦌) {g : T _⦋1⦌} (hg : Nonempty (Edge.mk' g).InvStruct)
    (h : t.app _ g = (proj t p).app _ ((sectionFamily t p).σ 0 x)) :
    IsCoCartesianEdge p (eval ((sectionFamily t p).σ 0 x) g h) := by
  let s := (proj t p).app _ x
  have hs : t.app _ g = S.σ 0 s := h.trans (σ_naturality_apply (proj t p) 0 x).symm
  have hmem : g ∈ (fibre t s).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, hs.symm⟩
  let g' : (fibre t s : SSet.{u}) _⦋1⦌ := ⟨g, hmem⟩
  obtain ⟨I⟩ :=
    IsCoCartesianEdge.invStruct_fibre (Edge.mk' g') (isCoCartesianEdge_of_invStruct t hg)
  let φ : (fibre t s : SSet.{u}) ⟶ E := valueMap (SSet.const x) (fibre t s).ι
    (by rw [fibre_ι_comp, const_comp])
  have hx : (SSet.const x : (fibre t s : SSet.{u}) ⟶ sectionFamily t p).app (op ⦋1⦌) g' =
      (sectionFamily t p).σ 0 x :=
    congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (sectionFamily t p).map r.op x) (Subsingleton.elim _ _)
  exact isCoCartesianEdge_of_invStruct p
    ⟨(I.map φ).ofEq (eval_congr hx rfl (h.trans (congrArg ((proj t p).app _) hx.symm)) h)⟩

/-- **Transports exist.** -/
theorem exists_isTransport [InnerFibration t] (ht : IsCoCartesianFibration (opFunctor.map t))
    (hp : IsCoCartesianFibration p) (x : (sectionFamily t p) _⦋0⦌) (f : S _⦋1⦌)
    (hf : S.δ 1 f = (proj t p).app _ x) :
    ∃ e : (sectionFamily t p) _⦋1⦌, (sectionFamily t p).δ 1 e = x ∧ (proj t p).app _ e = f ∧
      IsTransport e := by
  let c : Δ[0 + 1] ⟶ S := SSet.yonedaEquiv.symm f
  let L : (Δ[0 + 1] : SSet.{u}).Subcomplex := Λ[0 + 1, (0 : Fin 1).castSucc]
  have hL : (SSet.const x : (L : SSet.{u}) ⟶ sectionFamily t p) ≫ proj t p = L.ι ≫ c :=
    horn_one_zero_hom_ext (by
      refine Eq.trans ?_ (yonedaEquiv_symm_app_zero f).symm
      rw [hf, const_comp]
      exact SSet.const_app_vertex _ _)
  let F := partValue hL
  have hF : F ≫ p = (placedIn c t L).ι ≫ point c t := partValue_comp hL
  obtain ⟨R, hR, hR₁, hRA, hRc⟩ := exists_pull ht c 0
  have hle : placedIn c t L ≤ awayFrom c t 0 := fun d z hz l hl => by
    have hz' : (place c t).app d z ∈ (Λ[0 + 1, (0 : Fin 1).castSucc] :
      (Δ[0 + 1] : SSet.{u}).Subcomplex).obj d := hz
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hz'
    obtain ⟨j, hj⟩ := hz'
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists] at hj
    obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj.2
    exact hj.1 l hl
  have hRL : (placedIn c t L).ι ▷ Δ[1] ≫ R = fst _ _ ≫ (placedIn c t L).ι :=
    congrArg (Subcomplex.homOfLE hle ▷ Δ[1] ≫ ·) hRA
  obtain ⟨w₀, hw₀⟩ := exists_placedIn (L := L) (ι₀ ≫ R) fun d z => by
    rw [Category.assoc, hR]
    exact ι₀_pulling_mem_horn c t 0 z
  have hw₁ : (placedIn c t L).ι ≫ w₀ = 𝟙 _ := by
    rw [← cancel_mono (placedIn c t L).ι, Category.assoc, hw₀, ← ι₀_comp_assoc, hRL,
      ← Category.assoc, ι₀_fst]
  obtain ⟨H, hHp, hHA, hH₀, hHc⟩ := hp.exists_coCartesian_homotopy_of_mono (placedIn c t L).ι
    (w₀ ≫ F) (R ≫ point c t) (fst _ _ ≫ F)
    (by rw [Category.assoc, hF, reassoc_of% hw₀])
    (by rw [Category.assoc, hF, reassoc_of% hRL])
    (by rw [← Category.assoc, ι₀_fst, reassoc_of% hw₁, Category.id_comp])
    (fun k => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ hp.1 _)
  have hG : (ι₁ ≫ H) ≫ p = point c t := by
    rw [Category.assoc, hHp, reassoc_of% hR₁]
  have hGL : (placedIn c t L).ι ≫ ι₁ ≫ H = F := by
    rw [← ι₁_comp_assoc, hHA, ← Category.assoc, ι₁_fst, Category.id_comp]
  refine ⟨SSet.yonedaEquiv (SectionFamily.lift (ι₁ ≫ H) hG), ?_, ?_, fun y h hy => ?_⟩
  · refine (δ_one_yonedaEquiv _).trans ?_
    exact (congrArg (fun φ => φ.app _ hornZeroVertex) (ι_comp_lift_of_values hL hG hGL)).trans
      (SSet.const_app_vertex _ _)
  · exact SSet.yonedaEquiv.apply_symm_apply f
  · let e : (Δ[0 + 1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
    let z : (matchedPairs c t : SSet.{u}) _⦋1⦌ := ⟨(e, y), h.symm⟩
    refine (congrArg (IsCoCartesianEdge p) (eval_lift (g := ι₁ ≫ H) (hg := hG) e y h z.2)).mpr ?_
    refine isCoCartesianEdge_app_end hp.1 H z ?_ hHc
    rw [hH₀]
    have hs := isCartesian_app_start ht.1 (R ≫ point c t) z (by
      rw [reassoc_of% hR₁]
      exact hy) hRc
    have e₀ : (ι₀ ≫ R ≫ point c t).app _ z = (point c t).app _ (w₀.app _ z).1 :=
      congrArg (fun φ => (φ ≫ point c t).app _ z) hw₀.symm
    rw [e₀] at hs
    have e₁ : (toPart c t L ≫ SSet.const x).app _ (w₀.app _ z) = (sectionFamily t p).σ 0 x :=
      congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (sectionFamily t p).map r.op x) (Subsingleton.elim _ _)
    have e₂ := app_eq_of_comp_eq (toPart_comp hL) (w₀.app _ z)
    have e₃ := e₂.trans (congrArg ((proj t p).app _) e₁)
    exact (congrArg (IsCoCartesianEdge p) (eval_congr e₁ rfl e₂ e₃)).mpr
      (isCoCartesianEdge_eval_degenerate hp.1 x (nonempty_invStruct_of_cartesian ht.1 hs
        (e₃.trans (σ_naturality_apply (proj t p) 0 x).symm)) e₃)

/-- **Sections along a Cartesian fibration form a coCartesian fibration.** -/
theorem isCoCartesianFibration_proj (ht : IsCartesianFibration t) (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (proj t p) := by
  have := ht.1
  have ht' := isCoCartesianFibration_op_of_isCartesianFibration ht
  exact ⟨innerFibration_proj ht' hp.1, fun x f hf => by
    obtain ⟨e, h₁, h₂, h₃⟩ := exists_isTransport ht' hp x f hf
    exact ⟨e, h₁, h₂, h₃.isCoCartesianEdge ht' hp.1⟩⟩

end FurtherNotions.SectionsAlong
