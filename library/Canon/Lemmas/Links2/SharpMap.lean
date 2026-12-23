import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.InfinityCat.LeftStraighten.Family
import Canon.Lemmas.SSet.LoopSpacesDiscrete
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Base change of weak equivalences along a map of simplicial sets

Let `π : T ⟶ A` be a map of simplicial sets such that, over every simplex of `A`, the fibre over a
vertex includes into the part of `T` over the simplex by a weak homotopy equivalence.  Then the
base change along `π` of every weak homotopy equivalence is one.

The proof treats three kinds of maps in turn.  The parts of `T` over a horn and over its simplex are
glued from the parts over the faces.  For anodyne extensions one lifts against the simplicial set
over `A` that classifies the lifts of a map of `T` through a Kan fibration.  A general weak
equivalence is an anodyne extension followed by a trivial fibration.

## Main results

* `Published2.SharpMap.anodyneExtensions_preimage`: from horns to all anodyne extensions.
* `Published2.SharpMap.isWeakEquivalence_of_isPullback`: base change keeps weak equivalences.
* `Published2.SharpMap.isWeakEquivalence_vertex_of_fibration`: Kan fibrations satisfy the condition.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty
open SSet (Subcomplex anodyneExtensions)
open scoped SSet.modelCategoryQuillen

namespace Published2.SharpMap

variable {T A L E Y : SSet.{u}}

/-- The fibre product of `π` and `b`, as a subcomplex of the product. -/
def fibreProduct (π : T ⟶ A) (b : L ⟶ A) : (T ⊗ L).Subcomplex where
  obj d := {z | π.app d z.1 = b.app d z.2}
  map {d d'} θ := by
    rintro ⟨x, s⟩ h
    change π.app d' (T.map θ x) = b.app d' (L.map θ s)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg (A.map θ) h

/-- The fibre product is a pullback. -/
theorem isPullback_fibreProduct (π : T ⟶ A) (b : L ⟶ A) :
    IsPullback ((fibreProduct π b).ι ≫ fst T L) ((fibreProduct π b).ι ≫ snd T L) π b := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift (lift s.fst s.snd) ?_)
    (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · ext d z
    exact z.2
  · rintro d _ ⟨z, rfl⟩
    exact congrArg (fun φ : s.pt ⟶ A => φ.app d z) s.condition
  · rfl
  · rfl
  · ext d z
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun φ : s.pt ⟶ T => φ.app d z) h₁
    · exact congrArg (fun φ : s.pt ⟶ L => φ.app d z) h₂

variable (π : T ⟶ A) (v : T ⟶ Y) (p : E ⟶ Y)

/-- A lift through `p` of the map `v` on the part of `T` over the simplex `z` of `A`. -/
@[ext]
structure LiftOver {d : SimplexCategoryᵒᵖ} (z : A.obj d) : Type u where
  /-- The value at a simplex of `T` over a simplex of the closure of `z`. -/
  val {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : T.obj d') : π.app d' x = A.map θ z → E.obj d'
  app_val {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : T.obj d') (hx : π.app d' x = A.map θ z) :
    p.app d' (val θ x hx) = v.app d' x
  map_val {d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (θ' : d' ⟶ d'') (x : T.obj d')
    (hx : π.app d' x = A.map θ z) (hx' : π.app d'' (T.map θ' x) = A.map (θ ≫ θ') z) :
    E.map θ' (val θ x hx) = val (θ ≫ θ') (T.map θ' x) hx'

variable {π v p}

/-- Equal operators and equal simplices give equal values. -/
theorem LiftOver.val_congr {d d' : SimplexCategoryᵒᵖ} {z : A.obj d} (l : LiftOver π v p z)
    {θ θ' : d ⟶ d'} (hθ : θ = θ') {x x' : T.obj d'} (hx : x = x') (h : π.app d' x = A.map θ z) :
    l.val θ x h = l.val θ' x' (hx ▸ hθ ▸ h) := by
  subst hθ hx; rfl

variable (π v p)

/-- The simplicial set over `A` of the lifts through `p` of the map `v`. -/
def lifts : InfinityCat.LeftStraighten.Family A where
  Fibre z := LiftOver π v p z
  act {d d' z z'} φ hφ l :=
    { val := fun θ x hx => l.val (φ ≫ θ) x (by rw [Functor.map_comp_apply, hφ]; exact hx)
      app_val := fun θ x hx => l.app_val _ _ _
      map_val := fun θ θ' x hx hx' =>
        (l.map_val (φ ≫ θ) θ' x _ (by
          rw [Category.assoc, Functor.map_comp_apply, hφ]; exact hx')).trans
          (l.val_congr (Category.assoc _ _ _) rfl _) }
  act_id h l := by
    ext d' θ x hx
    exact l.val_congr (Category.id_comp θ) rfl _
  act_act θ h θ' h' l := by
    ext d' φ x hx
    exact l.val_congr (Category.assoc θ θ' φ).symm rfl _

variable {π v p}

/-- Simplices of the classifying object with equal projections and values are equal. -/
theorem lifts_ext {d : SimplexCategoryᵒᵖ} {t t' : (lifts π v p).total.obj d} (h : t.1 = t'.1)
    (h' : ∀ {d'} (θ : d ⟶ d') (x : T.obj d') (hx : π.app d' x = A.map θ t.1),
      t.2.val θ x hx = t'.2.val θ x (h ▸ hx)) : t = t' := by
  obtain ⟨z, l⟩ := t
  obtain ⟨z', l'⟩ := t'
  dsimp only at h
  subst h
  exact congrArg (Sigma.mk z) (LiftOver.ext (funext fun _ => funext fun θ => funext fun x =>
    funext fun hx => h' θ x hx))

/-- Equal simplices of the classifying object have equal values. -/
theorem lifts_val_eq {d d' : SimplexCategoryᵒᵖ} {t t' : (lifts π v p).total.obj d} (ht : t = t')
    {θ θ' : d ⟶ d'} (hθ : θ = θ') {x x' : T.obj d'} (hx : x = x')
    (h : π.app d' x = A.map θ t.1) :
    t.2.val θ x h = t'.2.val θ' x' (ht ▸ hx ▸ hθ ▸ h) := by
  subst ht hθ hx; rfl

/-- If `p` lifts against the parts of `T` over a subcomplex of `L`, for all maps of `L` to `A`, then
the classifying object lifts against this subcomplex. -/
theorem hasLiftingProperty_proj (D : L.Subcomplex)
    (h : ∀ b : L ⟶ A, HasLiftingProperty
      (D.preimage ((fibreProduct π b).ι ≫ snd T L)).ι p) :
    HasLiftingProperty D.ι (lifts π v p).proj := by
  refine ⟨fun {top b} sq => ?_⟩
  have hsq : ∀ {d} (s : (D : SSet.{u}).obj d), (top.app d s).1 = b.app d s.1 := fun s =>
    congrArg (fun φ : (D : SSet.{u}) ⟶ A => φ.app _ s) sq.w
  let P : SSet.{u} := fibreProduct π b
  let ρ : P ⟶ L := (fibreProduct π b).ι ≫ snd T L
  have hid : ∀ {d} (z : (D.preimage ρ : SSet.{u}).obj d),
      π.app d z.1.1.1 = A.map (𝟙 d) (top.app d ⟨z.1.1.2, z.2⟩).1 := fun {d} z =>
    (show π.app d z.1.1.1 = b.app d z.1.1.2 from z.1.2).trans
      ((hsq ⟨z.1.1.2, z.2⟩).symm.trans (Functor.map_id_apply A d _).symm)
  let u : (D.preimage ρ : SSet.{u}) ⟶ E :=
    { app := fun d => ↾fun z => (top.app d ⟨z.1.1.2, z.2⟩).2.val (𝟙 d) z.1.1.1 (hid z)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        have e := NatTrans.naturality_apply top θ (⟨z.1.1.2, z.2⟩ : (D : SSet.{u}).obj d)
        refine (lifts_val_eq e (θ' := 𝟙 d') rfl rfl (hid ((D.preimage ρ : SSet.{u}).map θ z))).trans
          ?_
        refine Eq.trans ?_ ((top.app d ⟨z.1.1.2, z.2⟩).2.map_val (𝟙 d) θ z.1.1.1 (hid z) ?_).symm
        exact (top.app d ⟨z.1.1.2, z.2⟩).2.val_congr (by simp) rfl _ }
  have := h b
  have sq' : CommSq u (D.preimage ρ).ι p ((fibreProduct π b).ι ≫ fst T L ≫ v) := ⟨by
    ext d z
    exact (top.app d ⟨z.1.1.2, z.2⟩).2.app_val _ _ _⟩
  let l : L ⟶ (lifts π v p).total :=
    { app := fun d => ↾fun s => ⟨b.app d s,
        { val := fun {d'} θ x hx => sq'.lift.app d' ⟨(x, L.map θ s),
            hx.trans (NatTrans.naturality_apply b θ s).symm⟩
          app_val := fun {d'} θ x hx =>
            congrArg (fun φ : P ⟶ Y => φ.app d' _) sq'.fac_right
          map_val := fun {d' d''} θ θ' x hx hx' => by
            refine (NatTrans.naturality_apply sq'.lift θ' _).symm.trans
              (congrArg (sq'.lift.app d'') (Subtype.ext (Prod.ext rfl ?_)))
            exact (Functor.map_comp_apply L θ θ' s).symm }⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun s => lifts_ext (NatTrans.naturality_apply b θ s)
          fun φ x hx => ?_
        exact congrArg (sq'.lift.app _) (Subtype.ext (Prod.ext rfl
          (Functor.map_comp_apply L θ φ s).symm)) }
  refine ⟨⟨⟨l, ?_, rfl⟩⟩⟩
  ext d s
  refine lifts_ext (hsq s).symm fun {d'} θ x hx => ?_
  have hx' : π.app d' x = b.app d' (L.map θ s.1) :=
    hx.trans (NatTrans.naturality_apply b θ s.1).symm
  let z : (D.preimage ρ : SSet.{u}).obj d' := ⟨⟨(x, L.map θ s.1), hx'⟩, D.map θ s.2⟩
  refine (congrArg (fun φ : (D.preimage ρ : SSet.{u}) ⟶ E => φ.app d' z) sq'.fac_left).trans ?_
  refine (lifts_val_eq (NatTrans.naturality_apply top θ s) (θ' := 𝟙 d') rfl rfl (hid z)).trans ?_
  exact (top.app d s).2.val_congr (by simp) rfl _

/-- If the classifying object lifts against a subcomplex of `A`, then a lift of `v` through `p` on
the part of `T` over the subcomplex extends to `T`. -/
theorem exists_lift_of_proj (D : A.Subcomplex) [HasLiftingProperty D.ι (lifts π v p).proj]
    {u : (D.preimage π : SSet.{u}) ⟶ E} (hu : u ≫ p = (D.preimage π).ι ≫ v) :
    ∃ w : T ⟶ E, (D.preimage π).ι ≫ w = u ∧ w ≫ p = v := by
  have hmem : ∀ {d d'} (s : (D : SSet.{u}).obj d) (θ : d ⟶ d') (x : T.obj d')
      (_ : π.app d' x = A.map θ s.1), π.app d' x ∈ D.obj d' := fun s θ x hx => by
    rw [hx]; exact D.map θ s.2
  let top : (D : SSet.{u}) ⟶ (lifts π v p).total :=
    { app := fun d => ↾fun s => ⟨s.1,
        { val := fun {d'} θ x hx => u.app d' ⟨x, hmem s θ x hx⟩
          app_val := fun {d'} θ x hx =>
            congrArg (fun φ : (D.preimage π : SSet.{u}) ⟶ Y => φ.app d' _) hu
          map_val := fun {d' d''} θ θ' x hx hx' =>
            (NatTrans.naturality_apply u θ' _).symm }⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun s => lifts_ext rfl fun φ x hx => rfl }
  have sq : CommSq top D.ι (lifts π v p).proj (𝟙 A) := ⟨rfl⟩
  have hsq : ∀ {d} (z : A.obj d), (sq.lift.app d z).1 = z := fun {d} z =>
    congrArg (fun φ : A ⟶ A => φ.app d z) sq.fac_right
  have hid : ∀ {d} (x : T.obj d), π.app d x = A.map (𝟙 d) (sq.lift.app d (π.app d x)).1 :=
    fun x => (hsq (π.app _ x)).symm.trans (Functor.map_id_apply A _ _).symm
  let w : T ⟶ E :=
    { app := fun d => ↾fun x => (sq.lift.app d (π.app d x)).2.val (𝟙 d) x (hid x)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have e : sq.lift.app d' (π.app d' (T.map θ x)) =
            (lifts π v p).total.map θ (sq.lift.app d (π.app d x)) := by
          rw [NatTrans.naturality_apply π, NatTrans.naturality_apply sq.lift]
        refine (lifts_val_eq e (θ' := 𝟙 d') rfl rfl (hid (T.map θ x))).trans ?_
        refine Eq.trans ?_ ((sq.lift.app d (π.app d x)).2.map_val (𝟙 d) θ x (hid x) ?_).symm
        exact (sq.lift.app d (π.app d x)).2.val_congr (by simp) rfl _ }
  refine ⟨w, ?_, ?_⟩
  · ext d x
    have e : sq.lift.app d (π.app d x.1) = top.app d ⟨π.app d x.1, x.2⟩ :=
      congrArg (fun φ : (D : SSet.{u}) ⟶ _ => φ.app d ⟨π.app d x.1, x.2⟩) sq.fac_left
    exact lifts_val_eq e (θ' := 𝟙 d) rfl rfl (hid x.1)
  · ext d x
    exact (sq.lift.app d (π.app d x)).2.app_val _ _ _

/-- If the parts of `T` over the horns of the simplices of `A` include into the parts over the
simplices by anodyne extensions, so do the parts of `T` over all subcomplexes whose inclusion is an
anodyne extension. -/
theorem anodyneExtensions_preimage
    (h : ∀ ⦃n : ℕ⦄ (i : Fin (n + 2)) (b : Δ[n + 1] ⟶ A), anodyneExtensions
      (Λ[n + 1, i].preimage ((fibreProduct π b).ι ≫ snd T Δ[n + 1])).ι)
    {D : A.Subcomplex} (hD : anodyneExtensions D.ι) : anodyneExtensions (D.preimage π).ι := by
  intro E Y p hp
  refine ⟨fun {u v} sq => ?_⟩
  have : HasLiftingProperty D.ι (lifts π v p).proj := by
    refine hD _ ?_
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    intro _ _ j hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact hasLiftingProperty_proj _ fun b => h i b p hp
  obtain ⟨w, h₁, h₂⟩ := exists_lift_of_proj D sq.w
  exact ⟨⟨⟨w, h₁, h₂⟩⟩⟩

/-! ### Horns -/

variable {P : SSet.{u}}

/-- The subcomplex `C` is contained in `D`, and the inclusion is a weak homotopy equivalence. -/
def IsEquivalenceLE (C D : P.Subcomplex) : Prop :=
  ∃ h : C ≤ D, HigherCat.IsWeakEquivalence (Subcomplex.homOfLE h)

/-- If the intersection of `C` and `D` includes into `D` by a weak equivalence, so does `C` into the
union. -/
theorem IsEquivalenceLE.le_sup {C D : P.Subcomplex} (h : IsEquivalenceLE (C ⊓ D) D) :
    IsEquivalenceLE C (C ⊔ D) := by
  have sq : Subcomplex.BicartSq (C ⊓ D) C D (C ⊔ D) := ⟨rfl, rfl⟩
  exact ⟨le_sup_left, HigherCat.IsWeakEquivalence.of_anodyneExtensions
    (MorphismProperty.of_isPushout sq.isPushout
      (TangleGeneral.anodyneExtensions_of_isWeakEquivalence h.2))⟩

/-- The parts of `P` over the nonempty unions of faces of a simplex, not all faces, include into the
part over the simplex by weak equivalences, if this holds for the single faces. -/
theorem isEquivalenceLE_faces {n : ℕ} {ρ : P ⟶ Δ[n]}
    (h : ∀ S V : Finset (Fin (n + 1)), S.Nonempty → S ⊆ V →
      IsEquivalenceLE ((SSet.stdSimplex.face S).preimage ρ) ((SSet.stdSimplex.face V).preimage ρ))
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) : ∀ {V : Finset (Fin (n + 1))}, S ⊂ V →
      IsEquivalenceLE ((⨆ j ∈ S, SSet.stdSimplex.face (V.erase j)).preimage ρ)
        ((SSet.stdSimplex.face V).preimage ρ) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton j =>
    intro V hV
    have hj : j ∈ V := hV.1 (Finset.mem_singleton_self j)
    obtain ⟨k, hk, hkj⟩ := Finset.exists_of_ssubset hV
    rw [Finset.iSup_singleton]
    exact h _ _ ⟨k, Finset.mem_erase.2 ⟨by simpa using hkj, hk⟩⟩ (Finset.erase_subset j V)
  | cons j S hj hS ih =>
    intro V hV
    obtain ⟨k, hk, hkS⟩ := Finset.exists_of_ssubset hV
    rw [Finset.mem_cons, not_or] at hkS
    have hSV : S ⊂ V.erase j := Finset.ssubset_iff_subset_ne.2
      ⟨fun i hi => Finset.mem_erase.2 ⟨fun h => hj (h ▸ hi), hV.1 (Finset.mem_cons_of_mem hi)⟩,
        fun h => hkS.2 (h ▸ Finset.mem_erase.2 ⟨hkS.1, hk⟩)⟩
    let U : (Δ[n] : SSet.{u}).Subcomplex := ⨆ i ∈ S, SSet.stdSimplex.face (V.erase i)
    let F : (Δ[n] : SSet.{u}).Subcomplex := SSet.stdSimplex.face (V.erase j)
    have hUF : U ⊓ F = ⨆ i ∈ S, SSet.stdSimplex.face ((V.erase j).erase i) := by
      have key : ∀ i, SSet.stdSimplex.face.{u} ((V.erase j).erase i) =
          SSet.stdSimplex.face (V.erase i) ⊓ F := fun i => by
        rw [SSet.stdSimplex.face_inter_face]
        congr 1
        ext a
        simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase]
        tauto
      simp only [key]
      ext d x
      simp only [U, Subfunctor.min_obj, Subfunctor.iSup_obj, Set.mem_inter_iff, Set.mem_iUnion,
        exists_prop]
      tauto
    have h₁ : IsEquivalenceLE (U.preimage ρ) ((U ⊔ F).preimage ρ) := by
      rw [Subcomplex.preimage_max]
      refine IsEquivalenceLE.le_sup ?_
      rw [← Subcomplex.preimage_min, hUF]
      exact ih hSV
    obtain ⟨h, h₂⟩ := ih (hSV.trans_subset (Finset.erase_subset j V))
    have hU : (⨆ i ∈ Finset.cons j S hj, SSet.stdSimplex.face (V.erase i)) = U ⊔ F := by
      rw [Finset.cons_eq_insert, Finset.iSup_insert, sup_comm]
    have hF : F.preimage ρ ≤ (SSet.stdSimplex.face V).preimage ρ := fun d _ hx =>
      (SSet.stdSimplex.face_le_face_iff _ _).2 (Finset.erase_subset j V) d hx
    rw [hU]
    exact ⟨sup_le h hF, h₁.2.of_comp_left h₂⟩

/-- The preimage of a subcomplex is a pullback. -/
theorem isPullback_preimage (C : L.Subcomplex) (ρ : P ⟶ L) :
    IsPullback (C.preimage ρ).ι (C.fromPreimage ρ) ρ C.ι := by
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift s.fst ?_)
    (fun s => rfl) (fun s => ?_) (fun s m h₁ _ => ?_)⟩⟩
  · rintro d _ ⟨z, rfl⟩
    change ρ.app d (s.fst.app d z) ∈ C.obj d
    rw [show ρ.app d (s.fst.app d z) = (s.snd.app d z).1 from
      congrArg (fun φ : s.pt ⟶ L => φ.app d z) s.condition]
    exact (s.snd.app d z).2
  · rw [← cancel_mono C.ι]
    exact s.condition
  · rw [← cancel_mono (C.preimage ρ).ι]
    exact h₁

/-- The part of `P` over a horn includes into `P` by an anodyne extension, if the parts of `P` over
the vertices of every face include into the part over the face by weak equivalences. -/
theorem anodyneExtensions_preimage_horn {n : ℕ} {ρ : P ⟶ Δ[n + 1]}
    (h : ∀ (a : Fin (n + 2)) (V : Finset (Fin (n + 2))), a ∈ V →
      IsEquivalenceLE ((SSet.stdSimplex.face {a}).preimage ρ)
        ((SSet.stdSimplex.face V).preimage ρ)) (i : Fin (n + 2)) :
    anodyneExtensions (Λ[n + 1, i].preimage ρ).ι := by
  have h' : ∀ S V : Finset (Fin (n + 2)), S.Nonempty → S ⊆ V →
      IsEquivalenceLE ((SSet.stdSimplex.face S).preimage ρ)
        ((SSet.stdSimplex.face V).preimage ρ) := by
    rintro S V ⟨a, ha⟩ hSV
    exact ⟨fun d _ hx => (SSet.stdSimplex.face_le_face_iff _ _).2 hSV d hx,
      (h a S ha).2.of_comp_left (h a V (hSV ha)).2⟩
  have hi : ({i}ᶜ : Finset (Fin (n + 2))).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by simpa using hj⟩
  have key := isEquivalenceLE_faces h' hi (V := Finset.univ) (by
    rw [Finset.ssubset_univ_iff, ne_eq, Finset.compl_eq_univ_iff]
    exact Finset.singleton_ne_empty i)
  have e : (⨆ j ∈ ({i}ᶜ : Finset (Fin (n + 2))),
      SSet.stdSimplex.face.{u} (Finset.univ.erase j)) = Λ[n + 1, i] := by
    rw [SSet.horn_eq_iSup, iSup_subtype]
    refine iSup_congr fun j => ?_
    rw [← Finset.compl_singleton]
    simp
  rw [e, SSet.stdSimplex.face_univ] at key
  have : IsIso (⊤ : P.Subcomplex).ι := inferInstanceAs (IsIso (Subcomplex.topIso P).hom)
  exact TangleGeneral.anodyneExtensions_of_isWeakEquivalence
    (key.2.comp (HigherCat.isWeakEquivalence_of_isIso (⊤ : P.Subcomplex).ι))

/-! ### The criterion -/

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The parts of `P` over a vertex and over a face that contains it, when `P` is the base change of
`q` to a simplex and the fibres of `q` over vertices include into the parts over simplices by weak
equivalences. -/
theorem isEquivalenceLE_vertex
    (h : ∀ ⦃n : ℕ⦄ (b : Δ[n] ⟶ B) (v : Δ[0] ⟶ Δ[n]) ⦃F T : SSet.{u}⦄ ⦃t : T ⟶ X⦄ ⦃ρ : T ⟶ Δ[n]⦄
      ⦃k : F ⟶ T⦄ ⦃r : F ⟶ Δ[0]⦄, IsPullback t ρ q b → IsPullback k r ρ v →
      HigherCat.IsWeakEquivalence k)
    {n : ℕ} {b : Δ[n] ⟶ B} {t : P ⟶ X} {ρ : P ⟶ Δ[n]} (sq : IsPullback t ρ q b) {a : Fin (n + 1)}
    {V : Finset (Fin (n + 1))} (ha : a ∈ V) :
    IsEquivalenceLE ((SSet.stdSimplex.face {a}).preimage ρ)
      ((SSet.stdSimplex.face V).preimage ρ) := by
  have hV : SSet.stdSimplex.face.{u} {a} ≤ SSet.stdSimplex.face V :=
    (SSet.stdSimplex.face_le_face_iff _ _).2 (Finset.singleton_subset_iff.2 ha)
  obtain ⟨m, hm⟩ : ∃ m, V.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem ha)
  let e : Δ[m] ≅ (SSet.stdSimplex.face.{u} V : SSet.{u}) :=
    SSet.stdSimplex.isoOfRepresentableBy
      (SSet.stdSimplex.faceRepresentableBy V m (V.orderIsoOfFin hm))
  let e₀ : Δ[0] ≅ (SSet.stdSimplex.face.{u} {a} : SSet.{u}) := SSet.stdSimplex.faceSingletonIso a
  have sqV := isPullback_preimage (SSet.stdSimplex.face V) ρ
  have sqa := isPullback_preimage (SSet.stdSimplex.face {a}) ρ
  have hk : (SSet.stdSimplex.face {a}).preimage ρ ≤ (SSet.stdSimplex.face V).preimage ρ :=
    fun d _ hx => hV d hx
  refine ⟨hk, ?_⟩
  have sq₁ : IsPullback (Subcomplex.homOfLE hk)
      ((SSet.stdSimplex.face {a}).fromPreimage ρ) ((SSet.stdSimplex.face V).fromPreimage ρ)
      (Subcomplex.homOfLE hV) := IsPullback.of_right sqa rfl sqV
  have sq₂ : IsPullback (((SSet.stdSimplex.face V).preimage ρ).ι ≫ t)
      ((SSet.stdSimplex.face V).fromPreimage ρ ≫ e.inv) q
      (e.hom ≫ (SSet.stdSimplex.face V).ι ≫ b) :=
    (sqV.paste_horiz sq).of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  have sq₃ : IsPullback (Subcomplex.homOfLE hk)
      ((SSet.stdSimplex.face {a}).fromPreimage ρ ≫ e₀.inv)
      ((SSet.stdSimplex.face V).fromPreimage ρ ≫ e.inv)
      (e₀.hom ≫ Subcomplex.homOfLE hV ≫ e.inv) :=
    sq₁.of_iso (Iso.refl _) (Iso.refl _) e₀.symm e.symm (by simp) (by simp) (by simp) (by simp)
  exact h _ _ sq₂ sq₃

/-- An anodyne extension is a monomorphism. -/
theorem anodyneExtensions_le_monomorphisms : anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  refine (retracts_monotone ?_).trans (retracts_le _)
  have h : (coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ≤ monomorphisms SSet.{u} := by
    rw [pushouts_le_iff, coproducts_le_iff]
    exact SSet.modelCategoryQuillen.J_le_monomorphisms
  exact (transfiniteCompositionsOfShape_monotone ℕ h).trans
    (transfiniteCompositionsOfShape_le _ _)

/-- **Weak equivalences are kept by base change along `q`**, if the fibre of `q` over a vertex of a
simplex includes into the part over the simplex by a weak equivalence. -/
theorem isWeakEquivalence_of_isPullback
    (h : ∀ ⦃n : ℕ⦄ (b : Δ[n] ⟶ B) (v : Δ[0] ⟶ Δ[n]) ⦃F T : SSet.{u}⦄ ⦃t : T ⟶ X⦄ ⦃ρ : T ⟶ Δ[n]⦄
      ⦃k : F ⟶ T⦄ ⦃r : F ⟶ Δ[0]⦄, IsPullback t ρ q b → IsPullback k r ρ v →
      HigherCat.IsWeakEquivalence k)
    {A' F : SSet.{u}} {a : A ⟶ B} {w : A' ⟶ A} (hw : HigherCat.IsWeakEquivalence w) {t : T ⟶ X}
    {π : T ⟶ A} {k : F ⟶ T} {r : F ⟶ A'} (sq : IsPullback t π q a) (sq' : IsPullback k r π w) :
    HigherCat.IsWeakEquivalence k := by
  let d := factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp
    SSet.modelCategoryQuillen.J.{u}.rlp w
  have hi : anodyneExtensions d.i := d.hi
  have : Mono d.i := anodyneExtensions_le_monomorphisms _ hi
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have hp : (monomorphisms SSet.{u}).rlp d.p :=
    TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
      ((HigherCat.IsWeakEquivalence.of_anodyneExtensions hi).of_comp_left (by rw [d.fac]; exact hw))
  -- the base change of the trivial fibration
  have sqZ := IsPullback.of_hasPullback π d.p
  have h₂ : HigherCat.IsWeakEquivalence (pullback.fst π d.p) :=
    CobordismLow.isWeakEquivalence_of_rlp fun j hj =>
      MorphismProperty.of_isPullback (P := (monomorphisms SSet.{u}).rlp) sqZ.flip hp j hj
  -- the base change of the anodyne extension
  let k' : F ⟶ pullback π d.p := pullback.lift k (r ≫ d.i) (by rw [Category.assoc, d.fac, sq'.w])
  have hk' : k' ≫ pullback.fst π d.p = k := pullback.lift_fst _ _ _
  have sq₁ : IsPullback k' r (pullback.snd π d.p) d.i :=
    IsPullback.of_right (by rw [hk', d.fac]; exact sq') (pullback.lift_snd _ _ _) sqZ
  let D : d.Z.Subcomplex := Subcomplex.range d.i
  let ρ := pullback.snd π d.p
  have hD : anodyneExtensions D.ι :=
    (anodyneExtensions.cancel_left_of_respectsIso (Subcomplex.toRange d.i) D.ι).1 hi
  have hT : anodyneExtensions (D.preimage ρ).ι := by
    refine anodyneExtensions_preimage (fun n i b => ?_) hD
    refine anodyneExtensions_preimage_horn (fun c V hc => ?_) i
    exact isEquivalenceLE_vertex h
      ((isPullback_fibreProduct ρ b).paste_horiz (sqZ.paste_horiz sq)) hc
  have sq₂ : IsPullback k' (r ≫ Subcomplex.toRange d.i) ρ D.ι :=
    sq₁.of_iso (Iso.refl _) (Iso.refl _) (asIso (Subcomplex.toRange d.i)) (Iso.refl _) (by simp)
      (by simp) (by simp [ρ]) (by simp [D])
  have h₁ : HigherCat.IsWeakEquivalence k' := by
    rw [← sq₂.isoIsPullback_hom_fst _ _ (isPullback_preimage D ρ)]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (HigherCat.IsWeakEquivalence.of_anodyneExtensions hT)
  rw [← hk']
  exact h₁.comp h₂

/-- The fibre of a Kan fibration over a vertex of a simplex includes into the part over the simplex
by a weak equivalence. -/
theorem isWeakEquivalence_vertex_of_fibration [Fibration q] {n : ℕ} {b : Δ[n] ⟶ B}
    {v : Δ[0] ⟶ Δ[n]} {F T : SSet.{u}} {t : T ⟶ X} {ρ : T ⟶ Δ[n]} {k : F ⟶ T} {r : F ⟶ Δ[0]}
    (sq : IsPullback t ρ q b) (sq' : IsPullback k r ρ v) : HigherCat.IsWeakEquivalence k := by
  have : Fibration ρ := HigherCat.fibration_of_isPullback sq
  have h₀ : HigherCat.HomotopyClass.mk (𝟙 (Δ[n] : SSet.{u})) =
      HigherCat.HomotopyClass.mk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (SSet.firstVertexHomotopy (𝟙 Δ[n]))).symm
  let g : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine HigherCat.isWeakEquivalence_of_isPullback_of_homotopyInverse g ?_ ?_ sq'
  · congr 1
    ext
  · have := HigherCat.HomotopyClass.mk_comp_congr_right (g ≫ v) h₀
    rwa [Category.comp_id, SSet.comp_const, ← h₀] at this

/-! ### Base change of maps over a base -/

/-- The base change of a map `w` over `B` along `q` is a base change of `w`. -/
theorem isPullback_baseChange {A' A : Over B} (w : A' ⟶ A) (q : X ⟶ B) :
    IsPullback ((Over.pullback q).map w).left (pullback.fst A'.hom q) (pullback.fst A.hom q)
      w.left := by
  have h₁ : ((Over.pullback q).map w).left ≫ pullback.fst A.hom q =
      pullback.fst A'.hom q ≫ w.left := pullback.lift_fst _ _ _
  have h₂ : ((Over.pullback q).map w).left ≫ pullback.snd A.hom q = pullback.snd A'.hom q :=
    pullback.lift_snd _ _ _
  refine IsPullback.of_right ?_ h₁ (IsPullback.of_hasPullback A.hom q).flip
  rw [Over.w, h₂]
  exact (IsPullback.of_hasPullback A'.hom q).flip

/-- The base change of a map over `B` does not depend on the choice of the fibre products. -/
theorem isWeakEquivalence_baseChange_iff {A' A : Over B} (w : A' ⟶ A) {F : SSet.{u}} {t : T ⟶ X}
    {π : T ⟶ A.left} {k : F ⟶ T} {r : F ⟶ A'.left} (sq : IsPullback t π q A.hom)
    (sq' : IsPullback k r π w.left) :
    HigherCat.IsWeakEquivalence ((Over.pullback q).map w).left ↔
      HigherCat.IsWeakEquivalence k := by
  let e : pullback A.hom q ≅ T := (IsPullback.of_hasPullback A.hom q).flip.isoIsPullback _ _ sq
  have he : e.hom ≫ π = pullback.fst A.hom q := IsPullback.isoIsPullback_hom_snd _ _ _ sq
  have sq₁ : IsPullback (((Over.pullback q).map w).left ≫ e.hom) (pullback.fst A'.hom q) π w.left :=
    (isPullback_baseChange w q).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp [he]) (by simp)
  have h : (sq₁.isoIsPullback _ _ sq').hom ≫ k = ((Over.pullback q).map w).left ≫ e.hom :=
    IsPullback.isoIsPullback_hom_fst _ _ _ sq'
  have he' := HigherCat.isWeakEquivalence_of_isIso e.hom
  have hk := HigherCat.isWeakEquivalence_of_isIso (sq₁.isoIsPullback _ _ sq').hom
  exact ⟨fun h' => hk.of_comp_left (by rw [h]; exact h'.comp he'),
    fun h' => he'.of_comp_right (by rw [← h]; exact hk.comp h')⟩

/-- The product of a map with a simplicial set is a base change of the map. -/
theorem isPullback_whiskerRight (g : T ⟶ A) (F : SSet.{u}) :
    IsPullback (g ▷ F) (fst T F) (fst A F) g := by
  refine IsPullback.of_right ?_ (whiskerRight_fst _ _)
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct A F) terminalIsTerminal).flip
  rw [whiskerRight_snd, terminalIsTerminal.comp_from]
  exact (IsPullback.of_is_product' (tensorProductIsBinaryProduct T F) terminalIsTerminal).flip

/-- The two vertices of the interval are different. -/
theorem vertex_ne : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠
    SSet.stdSimplex.δ 0 := by
  intro h
  have := congrArg (fun f => SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv f) 0) h
  revert this
  decide

/-- Two different vertices of the interval have an empty fibre product, which is not weakly
equivalent to a point. -/
theorem not_isWeakEquivalence_of_ne {v v' : (Δ[0] : SSet.{u}) ⟶ Δ[1]} (hv : v ≠ v') {F : SSet.{u}}
    {k r : F ⟶ Δ[0]} (sq : IsPullback k r v v') : ¬ HigherCat.IsWeakEquivalence k := by
  intro h
  obtain ⟨c, -⟩ := h.bijective_mapπ₀.surjective (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have e : v.app _ (k.app _ x) = v'.app _ (r.app _ x) :=
    congrArg (fun φ : F ⟶ Δ[1] => φ.app _ x) sq.w
  have hs : ∀ a b : (Δ[0] : SSet.{u}) _⦋0⦌, a = b := fun a b =>
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  exact hv (SSet.yonedaEquiv.injective ((congrArg (v.app _) (hs _ _)).trans
    (e.trans (congrArg (v'.app _) (hs _ _)))))

end Published2.SharpMap
