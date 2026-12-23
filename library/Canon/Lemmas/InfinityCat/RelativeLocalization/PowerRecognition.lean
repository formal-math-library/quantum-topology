import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.RelativeLocalization.OverFinPtd
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.InfinityCat.SymmetricMonoidalLocalization

/-!
# Recognition of the localisation of a category of tuples

Let `P : D ⥤ Fin_*` have strongly coCartesian lifts, let equivalences `Φ n` identify its fibre
over `{*, 1, …, n}` with the `n`-th power of a category `A`, let strongly coCartesian maps over
the `ρ^a` project to the components, and let a stable class `W` of vertical morphisms be the
componentwise one of a class `W₀` of `A`.  Then the localisation at `W` is symmetric monoidal, so
a symmetric monoidal map out of the nerve of `D` is a localisation at `W` as soon as it localises
`A` at `W₀` on tuples of length one (Lurie, *Higher algebra*, Remark 2.1.3.8).

## Main results

* `InfinityCat.RelativeLocalization.isSymMonFunctor_of_extension`: extensions along localisations;
* `InfinityCat.RelativeLocalization.exists_isSymmetricMonoidal_localization_of_powers`;
* `InfinityCat.RelativeLocalization.isInvertibleEdge_of_powers`: invertibility is componentwise;
* `InfinityCat.RelativeLocalization.isLocalizationAt_of_powers`: the recognition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.RelativeLocalization

open Operators CobordismGeneral.Localisation

variable {D : Type (u + 1)} [Category.{u} D] {P : D ⥤ FinPtd.{u + 1}}
  {A : Type (u + 1)} [Category.{u} A]

/-- A functor into the fibre over a pointed set lies over that pointed set. -/
theorem nerveMap_fibre_comp_operatorProj {B : Type (u + 1)} [Category.{u} B] {n : ℕ}
    (G : B ⥤ P.Fiber (FinPtd.of n)) :
    nerveMap (G ⋙ Functor.Fiber.fiberInclusion) ≫ operatorProj P = SSet.const (NFin.pt n) := by
  have : NFin.{u + 1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
  refine hom_ext_of_app_one fun z => ?_
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective z
  refine Eq.trans ?_ (InfinityCat.const_app_one (NFin.pt.{u + 1} n) _).symm
  refine ComposableArrows.ext₁ (G.obj a).2 (G.obj b).2 ?_
  have := (G.map f).2
  exact IsHomLift.fac' P (𝟙 (FinPtd.of n)) (G.map f).1

/-- A transformation between functors into fibres over a pointed map lies over that map. -/
theorem nerveHomotopy_comp_operatorProj {B : Type (u + 1)} [Category.{u} B] {m n : ℕ}
    {G : B ⥤ P.Fiber (FinPtd.of m)} {G' : B ⥤ P.Fiber (FinPtd.of n)}
    (η : G ⋙ Functor.Fiber.fiberInclusion ⟶ G' ⋙ Functor.Fiber.fiberInclusion)
    (g : FinPtd.of.{u + 1} m ⟶ FinPtd.of n) (hη : ∀ b, P.IsHomLift g (η.app b)) :
    nerveHomotopy η ≫ operatorProj P = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk g).edge := by
  have : NFin.{u + 1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · exact (ι₀_nerveHomotopy_assoc _ _).trans ((nerveMap_fibre_comp_operatorProj G).trans
      ((ι₀_snd_assoc _ _).trans ((const_comp _ _).trans (congrArg SSet.const
        (Edge.yonedaEquiv_symm_app_zero (nerve.edgeMk g))))).symm)
  · exact (ι₁_nerveHomotopy_assoc _ _).trans ((nerveMap_fibre_comp_operatorProj G').trans
      ((ι₁_snd_assoc _ _).trans ((const_comp _ _).trans (congrArg SSet.const
        (Edge.yonedaEquiv_symm_app_one (nerve.edgeMk g))))).symm)
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
    refine Eq.trans (congrArg ((operatorProj P).app (op ⦋1⦌))
      ((component_eq_app_σ (nerveHomotopy η) _).symm.trans (component_nerveHomotopy η b))) ?_
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have := hη b
    exact ComposableArrows.ext₁ (G.obj b).2 (G'.obj b).2 (IsHomLift.fac' P g (η.app b))

/-- **An extension of a symmetric monoidal map along a localisation over pointed finite sets is
symmetric monoidal.** -/
theorem isSymMonFunctor_of_extension (hp : ∀ (a : D) {d : FinPtd.{u + 1}} (φ : P.obj a ⟶ d),
      ∃ (b : D) (f : a ⟶ b), P.IsStronglyCocartesian φ f)
    {S : (nerve D) _⦋1⦌ → Prop} {E Q : SSet.{u + 1}} [Quasicategory E] {q₀ : E ⟶ NFin.{u + 1}}
    {q : Q ⟶ NFin.{u + 1}} (hq₀ : IsCoCartesianFibration q₀) (hq : IsCoCartesianFibration q)
    {L : nerve D ⟶ E} (hLq : IsSymMonFunctor (operatorProj P) q₀ L) (hL : IsLocalizationAt S L)
    {Λ : nerve D ⟶ Q} (hΛ : IsSymMonFunctor (operatorProj P) q Λ) {T : E ⟶ Q} (hTq : T ≫ q = q₀)
    (hover : AreNaturallyEquivalentOver q (L ≫ T) Λ) : IsSymMonFunctor q₀ q T := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.1
  have : Quasicategory Q := quasicategory_of_innerFibration q
  have hLTcc : ∀ {X Y : D} (φ : X ⟶ Y), P.IsStronglyCocartesian (P.map φ) φ →
      IsCoCartesianEdge q ((L ≫ T).app _ (ComposableArrows.mk₁ φ)) := fun φ hφ => by
    obtain ⟨H, h₀, h₁, hH⟩ := hover.areNaturallyEquivalent.symm
    rw [← h₁]
    refine isCoCartesianEdge_app_end hq.1 H _ ?_
      (isCoCartesianEdge_component_of_isInvertibleTransformation hq hH)
    rw [h₀]
    exact hΛ.2 _ (isCoCartesianEdge_operatorProj φ hφ)
  refine ⟨hTq, fun e he => ?_⟩
  refine isCoCartesianEdge_app_of_representatives hq₀ hq.1
    (fun a => ∃ x, a = L.app _ x) (fun y => ?_) ?_ he
  · obtain ⟨x, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt hL y
    exact ⟨_, ⟨x, rfl⟩, ⟨i.symm⟩⟩
  · rintro _ ⟨x, rfl⟩ j f
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    have hX : nerveEquiv (q₀.app _ (L.app (op ⦋0⦌) (nerveEquiv.symm X))) = P.obj X :=
      congrArg (fun G : nerve D ⟶ NFin.{u + 1} =>
        nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm X))) hLq.1
    obtain ⟨Y, φ, hφ⟩ := hp X (eqToHom hX.symm ≫ f)
    have := hφ.toIsHomLift
    have hY : P.obj Y = j := IsHomLift.codomain_eq P (eqToHom hX.symm ≫ f) φ
    have hφ' : P.IsStronglyCocartesian (P.map φ) φ :=
      (isUniversalArrow_of_isStronglyCocartesian hφ).isStronglyCocartesian (IsHomLift.map P φ)
    refine ⟨L.app _ (ComposableArrows.mk₁ φ), ?_, ?_,
      hLq.2 _ (isCoCartesianEdge_operatorProj φ hφ), hLTcc φ hφ'⟩
    · exact (δ_naturality_apply L 1 _).symm.trans
        (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    · have e := congrArg (fun G : nerve D ⟶ NFin.{u + 1} =>
        G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) hLq.1
      refine e.trans ?_
      refine ComposableArrows.ext₁ hX.symm hY ?_
      refine (IsHomLift.fac' P (eqToHom hX.symm ≫ f) φ).trans ?_
      simp only [eqToHom_trans_assoc, Category.assoc]
      rfl

/-- The component of a tuple at a position, as a tuple of length one. -/
abbrev componentTuple (n : ℕ) (a : Fin n) : (Fin n → A) ⥤ (Fin 1 → A) :=
  Functor.pi' fun _ => Pi.eval (fun _ : Fin n => A) a

variable {W : MorphismProperty D} {W₀ : MorphismProperty A}
  (hp : ∀ (a : D) {d : FinPtd.{u + 1}} (φ : P.obj a ⟶ d),
    ∃ (b : D) (f : a ⟶ b), P.IsStronglyCocartesian φ f)
  (hW : IsStableVertical P W)
  (Φ : ∀ n : ℕ, (Fin n → A) ⥤ P.Fiber (FinPtd.of.{u + 1} n))
  (hΦ : ∀ n, (Φ n).IsEquivalence)
  (π : ∀ n (a : Fin n), Φ n ⋙ Functor.Fiber.fiberInclusion ⟶
    (componentTuple n a ⋙ Φ 1) ⋙ Functor.Fiber.fiberInclusion)
  (hπ : ∀ n a K, P.IsStronglyCocartesian (FinPtd.rho.{u + 1} n a) ((π n a).app K))
  (hWΦ : ∀ n ⦃K L : Fin n → A⦄ (f : K ⟶ L), W ((Φ n).map f).1 ↔ ∀ a, W₀ (f a))

include hW in
/-- An isomorphism of a fibre is in a stable class. -/
theorem mem_fibre_of_isIso {n : ℕ} {x y : P.Fiber (FinPtd.of n)} (g : x ⟶ y) [IsIso g] :
    W g.1 := by
  have : IsIso g.1 := Functor.Fiber.fiberInclusion.map_isIso g
  refine hW.iso g.1 ?_
  rw [show P.obj x.1 = FinPtd.of n from x.2]
  exact g.2

include hp hW hΦ hπ hWΦ in
/-- **The localisation of a category of tuples is symmetric monoidal**, and on tuples of length
`n` it localises the `n`-th power. -/
theorem exists_isSymmetricMonoidal_localization_of_powers :
    ∃ (E : SSet.{u + 1}) (L : nerve D ⟶ E) (q : E ⟶ NFin.{u + 1})
      (l : nerve (Fin 1 → A) ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})),
      Quasicategory E ∧ IsSymmetricMonoidal q ∧ IsSymMonFunctor (operatorProj P) q L ∧
        IsLocalizationAt (nerveEdges W) L ∧
        l ≫ (fibre q (NFin.pt 1)).ι = nerveMap (Φ 1 ⋙ Functor.Fiber.fiberInclusion) ≫ L ∧
        IsLocalizationAt (nerveEdges fun (K K' : Fin 1 → A) (f : K ⟶ K') => ∀ a, W₀ (f a)) l := by
  obtain ⟨E, L, q, hE, hq, hLq, hL, hfib⟩ := exists_localization_over_finPtd hp hW
  choose l hlι hl using hfib
  have := hq.1
  let T : ∀ n, MorphismProperty (Fin n → A) := fun n _ _ f => ∀ a, W₀ (f a)
  have hTiso : ∀ n {K K' : Fin n → A} (f : K ⟶ K') [IsIso f], T n f := fun n K K' f _ =>
    (hWΦ n f).1 (mem_fibre_of_isIso hW ((Φ n).map f))
  have hTcomp : ∀ n {K K' K'' : Fin n → A} (f : K ⟶ K') (g : K' ⟶ K''),
      T n f → T n g → T n (f ≫ g) := fun n K K' K'' f g hf hg => (hWΦ n _).1 <| by
    rw [Functor.map_comp]
    exact hW.comp _ _ ((hWΦ n f).2 hf) ((hWΦ n g).2 hg)
  have : ∀ n, (T n).RespectsIso := fun n => MorphismProperty.RespectsIso.mk _
    (fun e f hf => hTcomp n _ _ (hTiso n e.hom) hf)
    (fun e f hf => hTcomp n _ _ hf (hTiso n e.hom))
  have : (T 1).ContainsIdentities := ⟨fun K => hTiso 1 (𝟙 K)⟩
  have hl' : ∀ n, IsLocalizationAt (nerveEdges (T n)) (nerveMap (Φ n) ≫ l n) := fun n => by
    have := hΦ n
    have : Quasicategory (fibre q (NFin.pt n) : SSet.{u + 1}) := quasicategory_fibre _ _
    let e := (Φ n).asEquivalence
    refine isLocalizationAt_nerveMap_comp_of_deformation (hl n) (Φ n) e.inverse
      (fun K K' f hf => (hWΦ n f).2 hf) (fun x y g hg => (hWΦ n _).1 ?_) e.unit
      (fun K => @hTiso n _ _ _ (e.unitIso.app K).isIso_hom) e.counitInv
      (fun x => @mem_fibre_of_isIso _ _ _ _ hW _ _ _ _ (e.counitIso.app x).symm.isIso_hom)
    rw [show (Φ n).map (e.inverse.map g) = e.counit.app x ≫ g ≫ e.counitInv.app y from
      e.fun_inv_map x y g]
    exact hW.comp _ _ (@mem_fibre_of_isIso _ _ _ _ hW _ _ _ _ (e.counitIso.app x).isIso_hom)
      (hW.comp _ _ hg (@mem_fibre_of_isIso _ _ _ _ hW _ _ _ _ (e.counitIso.app y).symm.isIso_hom))
  refine ⟨E, L, q, nerveMap (Φ 1) ≫ l 1, hE, ?_, hLq, hL,
    (Category.assoc _ _ _).trans ((congrArg (nerveMap (Φ 1) ≫ ·) (hlι 1)).trans rfl), hl' 1⟩
  refine isSymmetricMonoidal_of_fibre_localizations.{u, u + 1} (F := fun n => Fin n → A) hq T
    (fun n => nerveMap (Φ n) ≫ l n) hl' componentTuple (fun n => ?_)
    (fun n K K' f => ⟨fun h a _ => h a, fun h a => h a (0 : Fin 1)⟩) fun n a => ?_
  · exact
      { faithful := ⟨fun h => funext fun a => congrFun (congrFun h a) 0⟩
        full := ⟨fun f => ⟨fun a => f a 0, funext fun a => funext fun b => by
          obtain rfl := Fin.fin_one_eq_zero b
          rfl⟩⟩
        essSurj := ⟨fun Y => ⟨fun a => Y a 0, ⟨eqToIso (funext fun a => funext fun b =>
          congrArg (Y a) (Fin.fin_one_eq_zero b).symm)⟩⟩⟩ }
  · refine ⟨nerveHomotopy (π n a) ≫ L, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy (π n a) ≫ ·) hLq.1).trans
        (nerveHomotopy_comp_operatorProj (π n a) (FinPtd.rho.{u + 1} n a) fun K =>
          (hπ n a K).toIsHomLift))
    · obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective x
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
      exact hLq.2 _ (isCoCartesianEdge_operatorProj _ (hπ n a K))
    · rw [ι₀_nerveHomotopy_assoc, Category.assoc, hlι]
      rfl
    · rw [ι₁_nerveHomotopy_assoc, Category.assoc, hlι]
      rfl

include hW hΦ hπ hWΦ in
/-- **A symmetric monoidal map that inverts `W₀` on tuples of length one inverts `W`.** -/
theorem isInvertibleEdge_of_powers {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}}
    (hq : IsSymmetricMonoidal q) {Λ : nerve D ⟶ Q} (hΛ : IsSymMonFunctor (operatorProj P) q Λ)
    {l : nerve A ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre q (NFin.pt 1)).ι =
      nerveMap ((Functor.pi' fun _ : Fin 1 => 𝟭 A) ⋙ Φ 1 ⋙ Functor.Fiber.fiberInclusion) ≫ Λ)
    (hl : ∀ e, nerveEdges W₀ e →
      (fibre q (NFin.pt 1) : SSet.{u + 1}).IsInvertibleEdge (l.app _ e))
    (e : (nerve D) _⦋1⦌) (he : nerveEdges W e) : Q.IsInvertibleEdge (Λ.app _ e) := by
  obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  replace he : W φ := he
  have hv := hW.vertical φ he
  let n := (P.obj a).card
  have hb : P.obj b = P.obj a := @IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ (𝟙 (P.obj a)) φ hv
  let a' : P.Fiber (FinPtd.of n) := ⟨a, rfl⟩
  let b' : P.Fiber (FinPtd.of n) := ⟨b, hb⟩
  let g : a' ⟶ b' := ⟨φ, hv⟩
  have := hΦ n
  let u := (Φ n).objObjPreimageIso a'
  let v := (Φ n).objObjPreimageIso b'
  obtain ⟨f, hf⟩ := (Φ n).map_surjective (u.hom ≫ g ≫ v.inv)
  have hWf : W ((Φ n).map f).1 := by
    rw [hf]
    exact hW.comp _ _ (mem_fibre_of_isIso hW u.hom) (hW.comp _ _ he (mem_fibre_of_isIso hW v.inv))
  have hqcc := hq.isCoCartesianFibration
  have := hqcc.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory Q := quasicategory_of_innerFibration q
  have := quasicategory_fibre q (NFin.pt.{u + 1} n)
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  let G : nerve (Fin n → A) ⟶ (fibre q (NFin.pt n) : SSet.{u + 1}) :=
    Subcomplex.lift (nerveMap (Φ n ⋙ Functor.Fiber.fiberInclusion) ≫ Λ) (range_le_fibre _ _ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΛ.1).trans
        (nerveMap_fibre_comp_operatorProj (Φ n)))))
  have hGι : G ≫ (fibre q (NFin.pt n)).ι =
      nerveMap (Φ n ⋙ Functor.Fiber.fiberInclusion) ≫ Λ := Subcomplex.lift_ι _ _
  obtain ⟨F, hF, hFe⟩ := hq.segal n
  -- the components of the image are naturally those of the tuples of length one
  have hnat : ∀ i, AreNaturallyEquivalent (G ≫ F i)
      (nerveMap (Pi.eval (fun _ : Fin n => A) i) ≫ l) := fun i => by
    obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF i
    refine hqcc.areNaturallyEquivalent_transport (NFin.rho.{u + 1} n i)
      (h := G ▷ Δ[1] ≫ h) (h' := nerveHomotopy (π n i) ≫ Λ)
      ⟨(Category.assoc _ _ _).trans ((congrArg (G ▷ Δ[1] ≫ ·) hh).trans
        (whiskerRight_snd_assoc _ _ _)), fun k => ?_⟩
      ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hc _
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΛ.1).trans
        (nerveHomotopy_comp_operatorProj (π n i) (FinPtd.rho.{u + 1} n i) fun K =>
          (hπ n i K).toIsHomLift))
    · obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy (π n i) K]
      exact hΛ.2 _ (isCoCartesianEdge_operatorProj _ (hπ n i K))
    · rw [ι₀_comp_assoc, h₀, ι₀_nerveHomotopy_assoc, ← hGι]
    · rw [ι₁_comp_assoc, h₁]
      exact (Category.assoc _ _ _).symm
    · rw [ι₁_nerveHomotopy_assoc]
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hlι).trans ?_)).symm
      rfl
  let ε : Edge (X := nerve (Fin n → A)) _ _ := Edge.mk' (ComposableArrows.mk₁ f)
  have hcomp : ∀ i, IsInvertibleEdge (ε.map (G ≫ F i)) := fun i => by
    rw [isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hnat i), isInvertibleEdge_iff_edge]
    exact hl _ ((hWΦ n f).1 hWf i)
  have hG : IsInvertibleEdge (ε.map G) := by
    have := hFe.2.1
    refine hFe.isInvertibleEdge_of_map (ε.map G) (isInvertibleEdge_pi _ fun i => ?_)
    refine isInvertibleEdge_of_edge_eq ?_ (hcomp i)
    exact congrArg (fun t : (fibre q (NFin.pt n) : SSet.{u + 1}) ⟶ _ => t.app _ (ε.map G).edge)
      (Limits.Pi.lift_π F i).symm
  have hΛf : Q.IsInvertibleEdge (Λ.app _ (ComposableArrows.mk₁ ((Φ n).map f).1)) := by
    have h := LocalizationExistence.isInvertibleEdge_app (fibre q (NFin.pt n)).ι
      ((isInvertibleEdge_iff_edge _).1 hG)
    refine (congrArg Q.IsInvertibleEdge ?_).mp h
    refine (congrArg (fun t : nerve (Fin n → A) ⟶ Q => t.app _ ε.edge) hGι).trans
      (congrArg (Λ.app _) ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hiso : ∀ {x y : P.Fiber (FinPtd.of n)} (t : x ⟶ y) [IsIso t],
      Q.IsInvertibleEdge (Λ.app _ (ComposableArrows.mk₁ t.1)) := fun t _ =>
    have : IsIso t.1 := Functor.Fiber.fiberInclusion.map_isIso t
    LocalizationExistence.isInvertibleEdge_app Λ (isInvertibleEdge_nerve_mk₁ t.1)
  have hφ : φ = u.inv.1 ≫ ((Φ n).map f).1 ≫ v.hom.1 := by
    rw [hf]
    exact (congrArg Subtype.val (show g = u.inv ≫ (u.hom ≫ g ≫ v.inv) ≫ v.hom by simp))
  rw [hφ]
  exact isInvertibleEdge_app_comp Λ (hiso u.inv) (isInvertibleEdge_app_comp Λ hΛf (hiso v.hom))

include hp hW hΦ hπ hWΦ in
/-- **Recognition of the localisation of a category of tuples** on tuples of length one. -/
theorem isLocalizationAt_of_powers {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}}
    (hq : IsSymmetricMonoidal q) {Λ : nerve D ⟶ Q} (hΛ : IsSymMonFunctor (operatorProj P) q Λ)
    {l : nerve A ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre q (NFin.pt 1)).ι =
      nerveMap ((Functor.pi' fun _ : Fin 1 => 𝟭 A) ⋙ Φ 1 ⋙ Functor.Fiber.fiberInclusion) ≫ Λ)
    (hl : IsLocalizationAt (nerveEdges W₀) l) :
    IsLocalizationAt (nerveEdges W) Λ := by
  obtain ⟨E, L, q₀, l₀, hE, hq₀, hLq, hL, hl₀ι, hl₀⟩ :=
    exists_isSymmetricMonoidal_localization_of_powers hp hW Φ hΦ π hπ hWΦ
  have hqcc := hq.isCoCartesianFibration
  have := hqcc.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory Q := quasicategory_of_innerFibration q
  have hinv := isInvertibleEdge_of_powers hW Φ hΦ π hπ hWΦ hq hΛ hlι hl.1
  obtain ⟨T, hTq, hover⟩ :=
    exists_extension_over_of_isLocalizationAt hqcc hL hinv (hLq.1.trans hΛ.1.symm)
  have hT : IsSymMonFunctor q₀ q T :=
    isSymMonFunctor_of_extension hp hq₀.isCoCartesianFibration hqcc hLq hL hΛ hTq hover
  -- the restriction to tuples of length one
  let C : A ⥤ (Fin 1 → A) := Functor.pi' fun _ => 𝟭 A
  let R : (Fin 1 → A) ⥤ A := Pi.eval _ 0
  have hRC : R ⋙ C = 𝟭 _ := Functor.pi_ext _ _ fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rfl
  have : InnerFibration q₀ := hq₀.isCoCartesianFibration.1
  have := quasicategory_fibre q₀ (NFin.pt.{u + 1} 1)
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  have hid : ∀ M : A, W₀ (𝟙 M) := fun M =>
    (hWΦ 1 (C.map (𝟙 M))).1 (mem_fibre_of_isIso hW ((Φ 1).map (C.map (𝟙 M)))) 0
  have hl' : IsLocalizationAt (nerveEdges fun (K K' : Fin 1 → A) (f : K ⟶ K') => ∀ a, W₀ (f a))
      (nerveMap R ≫ l) := by
    refine isLocalizationAt_nerveMap_comp_of_deformation hl R C (fun _ _ f hf => hf 0)
      (fun _ _ f hf _ => hf) (eqToHom hRC.symm) (fun M a => ?_) (𝟙 _) (fun M => hid _)
    rw [eqToHom_app]
    have key : ∀ {K : Fin 1 → A} (h : M = K), W₀ (eqToHom h a) := fun {K} h => by
      subst h
      exact hid _
    exact key _
  let m : nerve (Fin 1 → A) ⟶ (fibre (operatorProj P) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ (nerveMap_fibre_comp_operatorProj (Φ 1)))
  have hfib : AreNaturallyEquivalent (l₀ ≫ fibreMap T hTq (NFin.pt 1)) (nerveMap R ≫ l) := by
    have hLT : (L ≫ T) ≫ q = operatorProj P :=
      (Category.assoc L T q).trans ((congrArg (L ≫ ·) hTq).trans hLq.1)
    have h₀ : m ≫ fibreMap (L ≫ T) hLT (NFin.pt 1) = l₀ ≫ fibreMap T hTq (NFin.pt 1) := by
      apply (cancel_mono (fibre q (NFin.pt 1)).ι).1
      refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L ≫ T)
          (Subcomplex.lift_ι _ _))).trans ?_))
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (l₀ ≫ ·)
        (Straightening.fibreMap_ι T hTq _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ T) hl₀ι).trans (Category.assoc _ _ _)))))
    have h₁ : m ≫ fibreMap Λ hΛ.1 (NFin.pt 1) = nerveMap R ≫ l := by
      apply (cancel_mono (fibre q (NFin.pt 1)).ι).1
      rw [Category.assoc, Straightening.fibreMap_ι, ← Category.assoc m, Subcomplex.lift_ι,
        Category.assoc, hlι, ← Category.assoc]
      refine congrArg (· ≫ Λ) ?_
      exact (congrArg (fun G => nerveMap (G ⋙ Φ 1 ⋙ Functor.Fiber.fiberInclusion)) hRC).symm
    exact h₀ ▸ h₁ ▸ (hover.fibreMap (hF := hLT) (hG := hΛ.1) (NFin.pt 1)).comp_left m
  obtain ⟨T₁, hT₁, hlT⟩ := exists_isEquivalence_of_isLocalizationAt hl₀ hl'
  have hT₁' : IsEquivalence (fibreMap T hTq (NFin.pt 1)) := hT₁.of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv (natEquiv_symm (natEquiv_of_comp hl₀ inferInstance
      (natEquiv_trans (natEquiv_of_areNaturallyEquivalent hfib) (natEquiv_symm hlT)))))
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hL (hT.isEquivalence_of_underlying hq₀ hq hT₁'))
    (natEquiv_of_areNaturallyEquivalent hover.areNaturallyEquivalent)

end InfinityCat.RelativeLocalization
