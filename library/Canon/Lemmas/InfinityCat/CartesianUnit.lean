import Canon.Lemmas.Checks.PointedMorita.Pointings
import Canon.Lemmas.InfinityCat.CartesianHomotopyIndex
import Canon.Lemmas.InfinityCat.ColimitOverLift
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.InitialUnit
import Canon.Lemmas.InfinityCat.Operators.CartesianInjections
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.PiAdjunction
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension

/-!
# Cartesian edges over injections when the unit is initial

Let `q : V ⟶ N(Fin_*)` be a symmetric monoidal infinity-category whose unit is an initial object, as
in the pointed objects of a symmetric monoidal infinity-category.  Then a family of objects indexed
by a finite set has a Cartesian edge over every injection into this set: the subfamily, each point
outside the image receiving the unit.  Indeed the transport along an injection is a product of
identities and of inclusions of the unit, and these have right adjoints.

Such an edge is coCartesian on the points, and an edge over an injection that is so is Cartesian.

## Main results

* `InfinityCat.HasInitialUnit.exists_isCartesianEdge`: the Cartesian edges.
* `InfinityCat.HasInitialUnit.isCoCartesianEdge_comp`: followed by a coCartesian edge over a map
  that forgets the points outside the image they are coCartesian.
* `InfinityCat.HasInitialUnit.isCartesianEdge_of_components`: the edges that are coCartesian on the
  points are Cartesian.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.Operators

noncomputable section

namespace InfinityCat

/-- A functor out of a contractible infinity-category whose values are initial has a right
adjoint. -/
theorem exists_adjunction_of_forall_isStronglyInitial {A D : SSet.QCat.{u}} (F : A ⟶ D)
    (a : A.obj _⦋0⦌)
    (hA : (MorphismProperty.monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from A.obj))
    (hF : ∀ x, IsStronglyInitial (F.hom.app _ x)) : ∃ G : D ⟶ A, Nonempty (Adjunction F G) := by
  refine exists_adjunction_of_overObjects F fun d => ?_
  obtain ⟨ε⟩ := (hF a).nonempty_edge d
  refine ⟨SSet.yonedaEquiv (overObjects.pointOfEdge ε), fun n σ _ => ?_⟩
  have : HasLiftingProperty ∂Δ[n + 1].ι (stdSimplex.isTerminalObj₀.from A.obj) :=
    hA _ (.infer_property _)
  have sq : CommSq (σ ≫ overObjects.base F.hom d) ∂Δ[n + 1].ι
      (stdSimplex.isTerminalObj₀.from A.obj) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨H, h₀, h₁, hH, -⟩ := IsInitialOver.exists_extension_ends
    (q := stdSimplex.isTerminalObj₀.from D.obj) (A := ∂Δ[n + 1]) (overObjects.homotopy σ)
    (sq.lift ≫ F.hom) (SSet.const d) (stdSimplex.isTerminalObj₀.from _)
    (by rw [overObjects.ι₀_homotopy, sq.fac_left_assoc])
    (by rw [overObjects.ι₁_homotopy, comp_const])
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun k b _ m τ _ _ hm => by
      obtain ⟨l, hl⟩ := hF _ m τ hm
      exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨overObjects.mk sq.lift H h₀ h₁, overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, overObjects.mk_base, sq.fac_left]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hH]

/-- The targets of two coCartesian edges with the same source over the same edge are joined by an
invertible edge of the fibre. -/
theorem IsCoCartesianEdge.exists_invStruct_target {X S : SSet.{u}} {p : X ⟶ S} [Quasicategory S]
    (hp : InnerFibration p) {s t : S _⦋0⦌} {f : Edge s t} {e e' : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (he' : IsCoCartesianEdge p e') (hf : p.app _ e = f.edge)
    (hf' : p.app _ e' = f.edge) (h : X.δ 1 e = X.δ 1 e') {x y : (fibre p t : SSet.{u}) _⦋0⦌}
    (hx : X.δ 0 e = x.1) (hy : X.δ 0 e' = y.1) : ∃ a : Edge x y, Nonempty a.InvStruct := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex e' h.symm (S.σ 1 f.edge)
    ((δ_comp_σ_succ_apply (1 : Fin 2) f.edge).trans hf.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) f.edge).trans hf'.symm)
  have hθ : p.app _ (X.δ 0 σ) = S.σ 0 t := by
    rw [δ_naturality_apply, hσ]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl f.edge).trans
      (congrArg (S.σ 0) f.tgt_eq)
  have hc : IsCoCartesianEdge p (X.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp σ (h₂.symm ▸ he) (h₁.symm ▸ he')
  exact ⟨Edge.mk ⟨X.δ 0 σ, (Subcomplex.mem_ofSimplex_obj_iff t _).2
    ⟨SimplexCategory.σ 0, hθ.symm⟩⟩
    (Subtype.ext ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) h₂).trans hx)))
    (Subtype.ext ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      ((congrArg (X.δ 0) h₁).trans hy))), IsCoCartesianEdge.invStruct_fibre _ hc⟩

namespace FinPtd

variable {m n : ℕ} (f : of.{u} m ⟶ of n)

open Classical in
/-- The number of points over a point of the target of an injection. -/
def fibreCard (t : Fin n) : ℕ :=
  if ∃ i, f i = some t then 1 else 0

open Classical in
/-- The map that forgets the points not over a given one. -/
def toFibre (t : Fin n) : of.{u} m ⟶ of (fibreCard f t) := fun i =>
  if h : f i = some t then some ⟨0, by rw [fibreCard, if_pos ⟨i, h⟩]; exact one_pos⟩ else none

variable {f}

/-- The map to the points over a given one is inert. -/
theorem isInert_toFibre (hinj : Function.Injective f) (t : Fin n) : IsInert (toFibre f t) := by
  intro z
  have hz : (z : ℕ) < fibreCard f t := z.2
  obtain ⟨i, hi⟩ : ∃ i, f i = some t := by
    by_contra h
    exact absurd hz (by simp [fibreCard, h])
  have h₁ : fibreCard f t = 1 := if_pos ⟨i, hi⟩
  refine ⟨i, (dif_pos hi).trans (congrArg some (Fin.ext (show 0 = (z : ℕ) by omega))),
    fun j hj => ?_⟩
  by_contra hne
  have : f j ≠ some t := fun h => hne (hinj (h.trans hi.symm))
  exact absurd ((dif_neg this).symm.trans hj) nofun

/-- A map followed by the projection to a point, in terms of the points over it. -/
theorem toFibre_comp_fold (t : Fin n) : toFibre f t ≫ fold (fibreCard f t) = f ≫ rho n t := by
  funext i
  change (toFibre f t i).bind _ = (f i).bind _
  by_cases h : f i = some t
  · rw [toFibre, dif_pos h, h]
    simp [rho, fold]
  · rw [toFibre, dif_neg h]
    rcases hi : f i with _ | s
    · rfl
    · have : s ≠ t := fun e => h (hi.trans (congrArg some e))
      simp [rho, this]

/-- Every point lies over one point. -/
theorem existsUnique_toFibre_ne_none (hf : ∀ i, f i ≠ none) (i : Fin m) :
    ∃! t, toFibre f t i ≠ none := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (hf i)
  refine ⟨t, ?_, fun s hs => ?_⟩
  · simp only [toFibre, dif_pos ht]
    exact nofun
  · by_contra h
    exact hs (dif_neg fun hi => h (Option.some.inj (hi.symm.trans ht)))

end FinPtd

open FinPtd

namespace HasInitialUnit

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hu : HasInitialUnit q) (hq : IsSymmetricMonoidal q)

include hu hq

/-- Every unit object is initial if one is. -/
theorem isStronglyInitial_app {F : (fibre q (NFin.pt 0) : SSet.{u}) ⟶ fibre q (NFin.pt 1)}
    (hF : IsAssociatedFunctor q (NFin.fold 0) F) (y : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌) :
    IsStronglyInitial (F.app _ y) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NFin.pt.{u} 1)
  obtain ⟨e, x, hqe, he, hex, hx⟩ := hu
  have ha : q.app _ (V.δ 1 e) = NFin.pt 0 :=
    (δ_naturality_apply q 1 e).trans ((congrArg (NFin.{u}.δ 1) hqe).trans (NFin.fold 0).src_eq)
  let a : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2 ha⟩
  have hi : ∀ b : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌, IsStronglyInitial b := fun b n σ _ => by
    have : HasLiftingProperty ∂Δ[n + 1].ι (stdSimplex.isTerminalObj₀.from
        (fibre q (NFin.pt 0) : SSet.{u})) := hq.rlp_fibre_zero _ _ (.infer_property _)
    have sq : CommSq σ ∂Δ[n + 1].ι (stdSimplex.isTerminalObj₀.from
        (fibre q (NFin.pt 0) : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  obtain ⟨c, ⟨I⟩⟩ := (hi a).exists_invStruct (hi y)
  obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF
  obtain ⟨d, ⟨J⟩⟩ := he.exists_invStruct_target hq.isCoCartesianFibration.1 (hc a) (x := x)
    (y := F.app _ a) hqe (by rw [← SSet.yonedaEquiv_comp, Category.assoc, hh, lift_snd_assoc,
      Category.id_comp, Equiv.apply_symm_apply]) (by rw [δ_one_component, h₀]; rfl) hex
    (by rw [δ_zero_component, h₁]; rfl)
  exact (hx.of_invStruct J).of_invStruct (I.map F)

/-- The transport from families of at most one object to their tensor products has a right
adjoint. -/
theorem exists_adjunction {k : ℕ} (hk : k ≤ 1)
    {F : (fibre q (NFin.pt k) : SSet.{u}) ⟶ fibre q (NFin.pt 1)}
    (hF : IsAssociatedFunctor q (NFin.fold k) F)
    (h₁ : Quasicategory (fibre q (NFin.pt k) : SSet.{u}))
    (h₂ : Quasicategory (fibre q (NFin.pt 1) : SSet.{u})) :
    ∃ G, Nonempty (Adjunction (C := ⟨_, h₁⟩) (D := ⟨_, h₂⟩) (ObjectProperty.homMk F) G) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain ⟨e, -, he, -⟩ := id hu
    have ha : q.app _ (V.δ 1 e) = NFin.pt 0 :=
      (δ_naturality_apply q 1 e).trans ((congrArg (NFin.{u}.δ 1) he).trans (NFin.fold 0).src_eq)
    exact exists_adjunction_of_forall_isStronglyInitial (A := ⟨_, h₁⟩) (D := ⟨_, h₂⟩) _
      ⟨_, (vertex_mem_fibre_iff _ _ _).2 ha⟩ (hq.rlp_fibre_zero _) (hu.isStronglyInitial_app hq hF)
  · have hid : FinPtd.fold.{u} 1 = 𝟙 _ := by
      funext i
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    obtain ⟨G, hG, -⟩ := exists_adjoints_of_isEquivalence (C := ⟨_, h₁⟩) (D := ⟨_, h₂⟩)
      (Φ := ObjectProperty.homMk F) (hF.isEquivalence_of_isInvertibleEdge
        hq.isCoCartesianFibration (by
          change (nerve FinPtd.{u}).IsInvertibleEdge (ComposableArrows.mk₁ (FinPtd.fold.{u} 1))
          rw [hid]
          exact SSet.isInvertibleEdge_nerve_mk₁ _))
    exact ⟨G, (Adjunction.nonempty_iff_bicategory _ _).2 hG⟩

variable {m n : ℕ} {f : of.{u} m ⟶ of n} (hf : ∀ i, f i ≠ none) (hinj : Function.Injective f)

include hf hinj

/-- **Every family of objects has a Cartesian edge over every injection into its set of indices.**
The unit is an initial object. -/
theorem exists_isCartesianEdge {y : V _⦋0⦌} (hy : q.app _ y = NFin.pt n) :
    ∃ e, V.δ 0 e = y ∧ q.app _ e = (nerve.edgeMk f).edge ∧ SSet.IsCartesianEdge q e := by
  have hc := hq.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hc.1
  have hQ := fun k => quasicategory_fibre q (NFin.pt.{u} k)
  have hQ' : ∀ k, Quasicategory (fibre (S := nerve FinPtd.{u}) q (nerveEquiv.symm (of k)) :
    SSet.{u}) := hQ
  have ex {k l : ℕ} (g : of.{u} k ⟶ of l) : ∃ F : (fibre q (NFin.pt k) : SSet.{u}) ⟶
      fibre q (NFin.pt l), IsAssociatedFunctor q (nerve.edgeMk g) F :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (nerve.edgeMk g)
  obtain ⟨T, hT⟩ := ex f
  choose A hA using fun t => ex (toFibre f t)
  choose F hF using fun t => ex (fold (fibreCard f t))
  obtain ⟨R, hR, hRe⟩ := hq.segal n
  have hE : IsEquivalence (Pi.lift A) := by
    have h := isEquivalence_pi_lift_of_partition (K := ULift.{u} (Fin n))
      (fun t => isInert_toFibre hinj t.down) (fun i => Equiv.ulift.existsUnique_congr_left.2
        (existsUnique_toFibre_ne_none hf i)) fun t => hA t.down
    let Z := fun t => (fibre q (NFin.pt (fibreCard f t)) : SSet.{u})
    let Q : (∏ᶜ fun t : ULift.{u} (Fin n) => Z t.down) ≅ ∏ᶜ Z :=
      { hom := Pi.lift fun t => Pi.π (fun t : ULift.{u} (Fin n) => Z t.down) ⟨t⟩
        inv := Pi.lift fun t => Pi.π _ t.down
        hom_inv_id := Pi.hom_ext _ _ fun t => by simp
        inv_hom_id := Pi.hom_ext _ _ fun t => by simp }
    have e : (Pi.lift fun t : ULift.{u} (Fin n) => A t.down) ≫ Q.hom = Pi.lift A :=
      Pi.hom_ext _ _ fun t => by simp [Q, Z]
    have := Q.isIso_hom
    exact e ▸ h.comp (isEquivalence_of_isIso _)
  choose G hG using fun t => hu.exists_adjunction hq (k := fibreCard f t) (by
    rw [fibreCard]; split_ifs <;> omega) (hF t) (hQ _) (hQ _)
  obtain ⟨adj⟩ := Adjunction.nonempty_pi fun t => (hG t).some
  have e : AreNaturallyEquivalent (T ≫ Pi.lift R) (Pi.lift A ≫ Limits.Pi.map F) := by
    have e₁ : T ≫ Pi.lift R = Pi.lift fun t => T ≫ R t := Pi.hom_ext _ _ fun t => by simp
    have e₂ : Pi.lift A ≫ Limits.Pi.map F = Pi.lift fun t => A t ≫ F t :=
      Pi.hom_ext _ _ fun t => by simp
    rw [e₁, e₂]
    refine AreNaturallyEquivalent.pi_lift fun t => ?_
    obtain ⟨W, hW⟩ := ex (f ≫ rho n t)
    exact (IsAssociatedFunctor.areNaturallyEquivalent_comp hc rfl hT (hR t) hW).trans
      (IsAssociatedFunctor.areNaturallyEquivalent_comp hc (toFibre_comp_fold t) (hA t) (hF t)
        hW).symm
  obtain ⟨G', ⟨adj'⟩⟩ := exists_rightAdjoint_of_equivalence
    (C := ⟨_, hQ m⟩) (D := ⟨_, hQ n⟩) (ObjectProperty.homMk T) adj
    (ΦC := ObjectProperty.homMk (Pi.lift A)) (ΦD := ObjectProperty.homMk (Pi.lift R)) hE hRe e
  exact exists_isCartesianEdge_of_hasTerminalArrows (s := NFin.pt m) (t := NFin.pt n) hc
    (nerve.edgeMk f) hT
    (hasTerminalArrows_of_isStronglyFinal adj'.exists_isStronglyFinal_overObjects) y hy

omit hf hinj in
/-- In the homotopy category there is one arrow over the map that forgets all points to each object
over `{*, 1}`. -/
theorem hasUniqueNullArrows : HasUniqueNullArrows (homotopyIndex q) := by
  obtain ⟨e, x, hqe, he, hex, hx⟩ := hu
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hq⟩
  have : Quasicategory V := Operators.quasicategory_total C
  have : Quasicategory (underlying q : SSet.{u}) := Operators.quasicategory_fibre_proj C _
  let ν : Edge (V.δ 1 e) x.1 := Edge.mk e rfl hex
  have : (homotopyIndex q).IsStronglyCocartesian (FinPtd.fold 0) (edgeClass C ν) :=
    IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C) (e := ν) he _ hqe
  refine hasUniqueNullArrows_of_unit (isOperatorCategory_homotopyIndex C) (edgeClass C ν)
    fun b hb => ?_
  obtain ⟨y, rfl⟩ := exists_fibreObj_eq C b hb
  obtain ⟨g⟩ := hx.nonempty_edge y
  refine ⟨Operators.fibreClass C g, IsHomLift.of_fac' _ _ _ ((mem_fibre_iff C x.1).1 x.2) hb
    ((map_edgeClass_fibre (C := C) (x := x) g).trans (by simp)), fun h hh => ?_⟩
  have := hh
  obtain ⟨g', rfl⟩ := Operators.exists_fibre_edge (C := C) (x := x) (y := y) h
    ((IsHomLift.fac' (homotopyIndex q) (𝟙 (FinPtd.of 1)) h).trans (by simp))
  exact edgeClass_fibre_congr C ((subsingleton_hom_of_isHomInitial hx.isHomInitial y).elim _ _)

/-- **A Cartesian edge over an injection followed by a coCartesian edge** over a map that forgets
the points outside the image is coCartesian. -/
theorem isCoCartesianEdge_comp {S : FinPtd.{u}} {g : of n ⟶ S}
    (hg : ∀ t, g t ≠ none → ∃ i, f i = some t) {a b c : V _⦋0⦌} {e : Edge a b} {r : Edge b c}
    {s : Edge a c} (σ : Edge.CompStruct e r s) (hef : q.app _ e.edge = (nerve.edgeMk f).edge)
    (hrg : q.app _ r.edge = (nerve.edgeMk g).edge) (he : SSet.IsCartesianEdge q e.edge)
    (hr : IsCoCartesianEdge q r.edge) : IsCoCartesianEdge q s.edge := by
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hq⟩
  have : Quasicategory V := Operators.quasicategory_total C
  have hs : edgeClass C e ≫ edgeClass C r = edgeClass C s :=
    Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated
  have hC : (homotopyIndex q).IsStronglyCartesian f (edgeClass C e) :=
    IsCartesianEdge.isStronglyCartesian_homMk (p := projNerve C) he f hef
  have hR : (homotopyIndex q).IsStronglyCocartesian g (edgeClass C r) :=
    IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C) hr g hrg
  exact isCoCartesianEdge_of_isUniversalArrow (C := C) s (hs ▸
    isUniversalArrow_comp_of_isCartesian (isOperatorCategory_homotopyIndex C)
      (hu.hasUniqueNullArrows hq) (IsHomLift.codomain_eq (homotopyIndex q) f (edgeClass C e)) hf
      hinj hg (edgeClass C e) (edgeClass C r))

/-- **An edge over an injection is Cartesian if it is coCartesian on the points.** -/
theorem isCartesianEdge_of_components {a b : V _⦋0⦌} {e : Edge a b}
    (hef : q.app _ e.edge = (nerve.edgeMk f).edge)
    (h : ∀ i t, f i = some t → ∃ (c : V _⦋0⦌) (r : Edge b c) (s : Edge a c),
      Nonempty (Edge.CompStruct e r s) ∧ q.app _ r.edge = (NFin.rho n t).edge ∧
        IsCoCartesianEdge q r.edge ∧ IsCoCartesianEdge q s.edge) :
    SSet.IsCartesianEdge q e.edge := by
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hq⟩
  have : Quasicategory V := Operators.quasicategory_total C
  have : InnerFibration (projNerve C) := hq.isCoCartesianFibration.1
  have hP : IsOperatorCategory (homotopyIndex q) := isOperatorCategory_homotopyIndex C
  have he : (homotopyIndex q).IsHomLift f (edgeClass C e) := isHomLift_homMk (projNerve C) e f hef
  have hb := IsHomLift.codomain_eq (homotopyIndex q) f (edgeClass C e)
  obtain ⟨x, π, hπ⟩ := hP.exists_isOperatorTuple hb
  have hs : (indexFunctor (projNerve C)).IsStronglyCartesian f (edgeClass C e) :=
    isStronglyCartesian_of_components hP (hu.hasUniqueNullArrows hq) hb hf hinj hπ
    (IsHomLift.domain_eq (homotopyIndex q) f (edgeClass C e)) (edgeClass C e) fun i t hi => by
      obtain ⟨c, r, s, ⟨σ⟩, hrρ, hr, hs⟩ := h i t hi
      have := hπ t
      have : (homotopyIndex q).IsStronglyCocartesian (FinPtd.rho n t) (edgeClass C r) :=
        IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C) hr _ hrρ
      have hs' : edgeClass C e ≫ edgeClass C r = edgeClass C s :=
        Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated
      exact IsUniversalArrow.comp_of_isStronglyCocartesian (φ := FinPtd.rho n t)
        (p := edgeClass C r) (hs' ▸ isUniversalArrow_edgeClass C hs)
  obtain ⟨e', he₀, hef', he'⟩ := hu.exists_isCartesianEdge hq hf hinj (y := b)
    (nerveEquiv.injective hb)
  exact isCartesianEdge_of_isCartesian_homMk (p := projNerve C) (e := Edge.mk e' rfl he₀) hef hef'
    he'

end HasInitialUnit

end InfinityCat
