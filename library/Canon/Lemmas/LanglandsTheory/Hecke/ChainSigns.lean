import Canon.Lemmas.LanglandsTheory.HalfTwist.PartLoopsOnCurve
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.KeptVertices

/-!
# Changes of sign of the roots of chains

Changing the signs of all roots of chains on the curve commutes with all maps of chains, those to
chains on discs included, as a ratio of two roots keeps its value.  On discs, changing the signs
of the roots of the runs that contain one marked input commutes with the maps that carry the
marked input to the marked one.

## Main definitions and results

* `LanglandsTheory.Hecke.markNeg`, `LanglandsTheory.Hecke.markNeg_naturality`
* `LanglandsTheory.Hecke.colourSign`, `LanglandsTheory.Hecke.colourSign_naturality`
* `LanglandsTheory.Hecke.curveNeg`, `LanglandsTheory.Hecke.eq_curveNeg_of_isNegation`
* `LanglandsTheory.Hecke.curveSign`: the natural change of all signs on the curve.
-/

universe u w

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.HeckeActionOperad
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.Hecke

section Discs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A run contains the input of the given number. -/
abbrev HasMark {ρ : FactorisationOperation.{w}} (D : RootSet ρ) (m : ℕ) : Prop :=
  m ∈ Fin.val '' D.carrier

/-- A run that is split contains an input exactly when one part does, and then only one. -/
theorem hasMark_split {ρ : FactorisationOperation.{w}} {D₁ D₂ D₃ : RootSet ρ}
    (h : RootSet.IsSplit D₁ D₂ D₃) (m : ℕ) :
    (HasMark D₃ m ↔ HasMark D₁ m ∨ HasMark D₂ m) ∧ ¬ (HasMark D₁ m ∧ HasMark D₂ m) := by
  refine ⟨?_, ?_⟩
  · rw [HasMark, ← h.union_eq, Set.image_union]
    rfl
  · rintro ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    obtain rfl := Fin.ext hab
    exact Set.disjoint_left.1 h.disjoint ha hb

open Classical in
/-- A semilinear map with its sign changed when a proposition holds. -/
def signIf {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module S N] (p : Prop) (f : M →ₛₗ[σ] N) : M →ₛₗ[σ] N :=
  if p then -f else f

theorem signIf_pos {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] {p : Prop} (hp : p)
    (f : M →ₛₗ[σ] N) (x : M) : signIf p f x = -f x := by
  rw [signIf, if_pos hp, LinearMap.neg_apply]

theorem signIf_neg {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] {p : Prop} (hp : ¬ p)
    (f : M →ₛₗ[σ] N) (x : M) : signIf p f x = f x := by
  rw [signIf, if_neg hp]

/-- The change of the signs of the roots of the runs that contain a marked input. -/
def markNeg (A : RootedChainPoint.{u, w} k H X) (m : ℕ) : A ⟶ A where
  chain := ChainPoint.Hom.id A.chain
  root {D _} h := signIf (HasMark D m) ((RootedChainPoint.Hom.id A).root h)
  span_root {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    by_cases hm : HasMark D m
    · exact top_unique fun x _ =>
        Submodule.subset_span ⟨-x, (signIf_pos hm _ _).trans (neg_neg x)⟩
    · exact top_unique fun x _ => Submodule.subset_span ⟨x, signIf_neg hm _ _⟩
  root_square {D D'} h x y := by
    have e : ∀ a b : A.root D', (-a) ⊗ₜ[A.chain.algebra] (-b) = a ⊗ₜ b := fun a b => by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    refine Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _) (congrArg (A.square D')
      ?_)) ((RootedChainPoint.Hom.id A).root_square h x y)
    by_cases hm : HasMark D m
    · exact (congrArg₂ (fun a b => a ⊗ₜ[A.chain.algebra] b) (signIf_pos hm _ x)
        (signIf_pos hm _ y)).trans (e _ _)
    · exact congrArg₂ (fun a b => a ⊗ₜ[A.chain.algebra] b) (signIf_neg hm _ x) (signIf_neg hm _ y)
  root_mul {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y := by
    have key := (RootedChainPoint.Hom.id A).root_mul h₁ h₂ h₃ h h' x y
    have nl : ∀ (a : A.root E₁) (b : A.root E₂),
        A.mul h' ((-a) ⊗ₜ b) = -A.mul h' (a ⊗ₜ b) := fun a b => by
      rw [TensorProduct.neg_tmul, map_neg]
    have nr : ∀ (a : A.root E₁) (b : A.root E₂),
        A.mul h' (a ⊗ₜ (-b)) = -A.mul h' (a ⊗ₜ b) := fun a b => by
      rw [TensorProduct.tmul_neg, map_neg]
    obtain ⟨hor, hnot⟩ := hasMark_split h m
    by_cases p₁ : HasMark D₁ m
    · have p₂ : ¬ HasMark D₂ m := fun p => hnot ⟨p₁, p⟩
      exact (signIf_pos (hor.2 (Or.inl p₁)) _ _).trans ((congrArg Neg.neg key).trans
        ((nl _ _).symm.trans (congrArg₂ (fun a b => A.mul h' (a ⊗ₜ b))
          (signIf_pos p₁ _ x).symm (signIf_neg p₂ _ y).symm)))
    · by_cases p₂ : HasMark D₂ m
      · exact (signIf_pos (hor.2 (Or.inr p₂)) _ _).trans ((congrArg Neg.neg key).trans
          ((nr _ _).symm.trans (congrArg₂ (fun a b => A.mul h' (a ⊗ₜ b))
            (signIf_neg p₁ _ x).symm (signIf_pos p₂ _ y).symm)))
      · exact (signIf_neg (fun p => (hor.1 p).elim p₁ p₂) _ _).trans (key.trans
          (congrArg₂ (fun a b => A.mul h' (a ⊗ₜ b))
            (signIf_neg p₁ _ x).symm (signIf_neg p₂ _ y).symm))

variable {A B : RootedChainPoint.{u, w} k H X} {m m' : ℕ}

/-- The value at a run with the marked input. -/
theorem markNeg_root_pos {D : RootSet A.chain.operation}
    (h : RootSet.IsComap (markNeg A m).chain.operation D D) (hm : HasMark D m) (x : A.root D) :
    (markNeg A m).root h x = -x :=
   (signIf_pos hm _ x).trans rfl

/-- The value at a run without it. -/
theorem markNeg_root_neg {D : RootSet A.chain.operation}
    (h : RootSet.IsComap (markNeg A m).chain.operation D D) (hm : ¬ HasMark D m) (x : A.root D) :
    (markNeg A m).root h x = x :=
  (signIf_neg hm _ x).trans rfl

/-- **Naturality**: the changes of sign commute with a map over which the runs with the marked
inputs correspond. -/
theorem markNeg_naturality (φ : A ⟶ B) (h : ∀ D' : RootSet B.chain.operation,
      HasMark (RootSet.comap (RootedChainPoint.Hom.chain φ).operation D') m ↔ HasMark D' m') :
    markNeg A m ≫ φ = φ ≫ markNeg B m' := by
  refine RootedChainPoint.Hom.ext' ((ChainPoint.Hom.id_comp _).trans
    (ChainPoint.Hom.comp_id _).symm) fun {D D'} h₁ h₂ x => ?_
  have hD : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D D' :=
    Eq.mp (congrArg (fun c : ChainPoint.Hom A.chain B.chain => RootSet.IsComap c.operation D D')
      (ChainPoint.Hom.comp_id _)) h₂
  have hA : RootSet.IsComap (markNeg A m).chain.operation D D := RootSet.isComap_id_iff.2 rfl
  have hB : RootSet.IsComap (markNeg B m').chain.operation D' D' := RootSet.isComap_id_iff.2 rfl
  refine (RootedChainPoint.Hom.comp_root (markNeg A m) φ h₁ hA hD x).trans
    (Eq.trans ?_ (RootedChainPoint.Hom.comp_root φ (markNeg B m') h₂ hD hB x).symm)
  obtain rfl := hD.eq_comap
  by_cases hm : HasMark D' m'
  · rw [markNeg_root_pos hA ((h D').2 hm), markNeg_root_pos hB hm, map_neg]
  · rw [markNeg_root_neg hA (fun p => hm ((h D').1 p)), markNeg_root_neg hB hm]

/-- It squares to one. -/
theorem markNeg_comp_self (A : RootedChainPoint.{u, w} k H X) (m : ℕ) :
    markNeg A m ≫ markNeg A m = 𝟙 A := by
  refine RootedChainPoint.Hom.ext' (ChainPoint.Hom.id_comp _) fun {D D'} h h' x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h'
  have hA : RootSet.IsComap (markNeg A m).chain.operation D D := RootSet.isComap_id_iff.2 rfl
  refine (RootedChainPoint.Hom.comp_root _ _ h hA hA x).trans ?_
  by_cases hm : HasMark D m
  · rw [markNeg_root_pos hA hm, markNeg_root_pos hA hm, neg_neg]
    rfl
  · rw [markNeg_root_neg hA hm, markNeg_root_neg hA hm]
    rfl

/-- Without the marked input in a run it changes nothing. -/
theorem markNeg_eq_id (h : ∀ D : RootSet A.chain.operation, ¬ HasMark D m) :
    markNeg A m = 𝟙 A := by
  refine RootedChainPoint.Hom.ext' rfl fun {D D'} h₁ h₂ x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h₂
  rw [markNeg_root_neg h₁ (h D)]
  rfl

/-- With the marked input in every run it changes the sign of every root. -/
theorem isNegation_markNeg {A : RootedChainPoint.{u, u + 1} k H X}
    (hne : Nonempty (RootSet A.chain.operation)) [Subsingleton (RootSet A.chain.operation)]
    (h : ∀ D : RootSet A.chain.operation, HasMark D m) :
    RootedChainPoint.IsNegation (markNeg A m) := by
  refine ⟨hne, inferInstance, rfl, fun {D D'} h₁ e x => ?_⟩
  subst e
  exact markNeg_root_pos h₁ (h D) x

/-- A change of all signs is the change at an input of all runs. -/
theorem eq_markNeg_of_isNegation {A : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ A}
    (hf : RootedChainPoint.IsNegation f) (h : ∀ D : RootSet A.chain.operation, HasMark D m) :
    f = markNeg A m := by
  refine RootedChainPoint.Hom.ext' hf.2.2.1 fun {D D'} h₁ h₂ x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h₂
  rw [markNeg_root_pos h₂ (h D)]
  exact hf.2.2.2 h₁ rfl x

/-- The change of sign at a marked input of a chain over a colour. -/
def colourNeg (B : RootedColourChain.{u, w} k H X) (m : ℕ) : B ⟶ B :=
  ⟨𝟙 _, markNeg B.point m, (𝟙 B.colourChain : B.colourChain ⟶ B.colourChain).operation_eq⟩

/-- It squares to one. -/
theorem colourNeg_comp_self (B : RootedColourChain.{u, w} k H X) (m : ℕ) :
    colourNeg B m ≫ colourNeg B m = 𝟙 B :=
  RootedColourChain.Hom.ext' (Category.id_comp _) (markNeg_comp_self B.point m)

/-- A property of the runs of the same operation. -/
theorem forall_rootSet_of_eq {ρ ρ' : FactorisationOperation.{w}} (e : ρ = ρ') (p : Prop → Prop)
    (h : ∀ D : RootSet ρ', p (HasMark D m)) (D : RootSet ρ) : p (HasMark D m) := by
  subst e
  exact h D

/-- Every run contains the only input over the output. -/
theorem hasMark_of_forall (B : RootedColourChain.{u, w} k H X)
    (h : ∀ a : Fin B.operation.src.points.index.card,
      B.operation.hom.points.index a = some B.operation.root → (a : ℕ) = m)
    (D : RootSet B.point.chain.operation) : HasMark D m :=
  forall_rootSet_of_eq B.operation_eq id (fun D' =>
    have ⟨a, ha⟩ := D'.nonempty
    ⟨a, ha, h a (D'.subset_heckeInputs ha).2⟩) D

/-- No run contains an input outside those over the output. -/
theorem not_hasMark_of_forall (B : RootedColourChain.{u, w} k H X)
    (h : ∀ a : Fin B.operation.src.points.index.card, (a : ℕ) = m →
      B.operation.hom.points.index a ≠ some B.operation.root)
    (D : RootSet B.point.chain.operation) : ¬ HasMark D m :=
  forall_rootSet_of_eq B.operation_eq Not (fun D' ⟨a, ha, hm⟩ =>
    h a hm (D'.subset_heckeInputs ha).2) D

/-- A map of operations carries a marked Hecke input to a marked one. -/
def Carries {ρ ρ' : InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}} (f : ρ ⟶ ρ')
    (m m' : ℕ) : Prop :=
  ∃ (a : Fin ρ.src.points.index.card) (a' : Fin ρ'.src.points.index.card),
    (a : ℕ) = m ∧ (a' : ℕ) = m' ∧ (ρ.src.points.colour a).isHecke = true ∧
      f.pre.points.index a = some a'

/-- Equal operations may be exchanged at both ends. -/
theorem carries_eqToHom_comp {ρ₁ ρ ρ' ρ₂ : InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}}
    (h : ρ₁ = ρ) (f : ρ ⟶ ρ') (h' : ρ' = ρ₂) (m m' : ℕ) :
    Carries (eqToHom h ≫ f ≫ eqToHom h') m m' ↔ Carries f m m' := by
  subst h h'
  simp

/-- An identification carries a Hecke input to itself. -/
theorem carries_eqToHom {ρ ρ' : InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}}
    (h : ρ = ρ') (a : Fin ρ.src.points.index.card)
    (ha : (ρ.src.points.colour a).isHecke = true) : Carries (eqToHom h) a a := by
  subst h
  exact ⟨a, a, rfl, rfl, ha, rfl⟩

/-- Runs with the marked inputs correspond along a map that carries one to the other. -/
theorem hasMark_comap {B C : RootedColourChain.{u, w} k H X} (φ : B ⟶ C)
    (hc : Carries (RootedColourChain.Hom.operation φ) m m')
    (D' : RootSet C.point.chain.operation) :
    HasMark (RootSet.comap
        (RootedChainPoint.Hom.chain (RootedColourChain.Hom.point φ)).operation D') m ↔
      HasMark D' m' := by
  have key : ∀ {a a' b b' : FactorisationOperation.{w}} (N : a ⟶ b) (M : a' ⟶ b')
      (p : a = a') (q : b = b'), eqToHom p.symm ≫ N ≫ eqToHom q = M →
      (∀ D' : RootSet b', HasMark (RootSet.comap M D') m ↔ HasMark D' m') →
      ∀ D' : RootSet b, HasMark (RootSet.comap N D') m ↔ HasMark D' m' := by
    intro a a' b b' N M p q e h
    subst p q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
    exact e ▸ h
  refine key _ _ B.operation_eq C.operation_eq (RootedColourChain.Hom.operation_eq φ)
    (fun E => ?_) D'
  obtain ⟨a, a', ha, ha', hk, hi⟩ := hc
  constructor
  · rintro ⟨c, ⟨-, x, hx, hcx, -⟩, hcm⟩
    obtain rfl : c = a := Fin.ext (hcm.trans ha.symm)
    exact ⟨x, hx, (congrArg Fin.val (Option.some_injective _ (hcx.symm.trans hi))).trans ha'⟩
  · rintro ⟨x, hx, hxm⟩
    obtain rfl : x = a' := Fin.ext (hxm.trans ha'.symm)
    exact ⟨a, ⟨hk, x, hx, hi, (E.subset_heckeInputs hx).2⟩, ha⟩

/-- **Naturality over a colour.** -/
theorem colourNeg_naturality {B C : RootedColourChain.{u, w} k H X} (φ : B ⟶ C)
    (hc : Carries (RootedColourChain.Hom.operation φ) m m') :
    colourNeg B m ≫ φ = φ ≫ colourNeg C m' :=
  RootedColourChain.Hom.ext' ((Category.id_comp _).trans (Category.comp_id _).symm)
    (markNeg_naturality _ (hasMark_comap φ hc))

end Discs

section Curve

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- The change of the signs of all roots of a chain on the curve. -/
def curveNeg (A : RootedGlobalChain.{u, u + 1} L) : A ⟶ A :=
  (exists_isNegation_onCurve A).choose

theorem isNegation_curveNeg (A : RootedGlobalChain.{u, u + 1} L) :
    RootedGlobalChain.IsNegation (curveNeg A) :=
  (exists_isNegation_onCurve A).choose_spec

/-- It is the only one. -/
theorem eq_curveNeg_of_isNegation {A : RootedGlobalChain.{u, u + 1} L} {f : A ⟶ A}
    (hf : RootedGlobalChain.IsNegation f) : f = curveNeg A := by
  have hn := isNegation_curveNeg A
  refine RootedGlobalChain.Hom.ext' (hf.1.trans hn.1.symm) fun {D c} h h' =>
    AddMonoidHom.ext fun x => ?_
  have e : D = c := h.trans ((congrArg (fun g : GlobalChain.Hom A.chain A.chain =>
    c.lift g.operation) hf.1).trans (Subtype.ext c.1.lift_id))
  exact (hf.2 h e x).trans (hn.2 h' e x).symm

/-- The image of a root. -/
theorem curveNeg_root {A : RootedGlobalChain.{u, u + 1} L} {D : GlobalCut A.chain.operation}
    (h : D = D.lift (curveNeg A).chain.operation) (x : A.root D) :
    ((curveNeg A).root h).root x = -x :=
  (isNegation_curveNeg A).2 h rfl x

/-- An endomorphism over the identity lifts every cut to itself. -/
theorem eq_lift_curveNeg {A : RootedGlobalChain.{u, u + 1} L} (D : GlobalCut A.chain.operation) :
    D = D.lift (curveNeg A).chain.operation :=
  (congrArg (fun g : GlobalChain.Hom A.chain A.chain => D.lift g.operation)
    (isNegation_curveNeg A).1 |>.trans (Subtype.ext D.1.lift_id)).symm

/-- It squares to one. -/
theorem curveNeg_comp_self (A : RootedGlobalChain.{u, u + 1} L) :
    curveNeg A ≫ curveNeg A = 𝟙 A := by
  have hc : (RootedGlobalChain.Hom.comp (curveNeg A) (curveNeg A)).chain =
      GlobalChain.Hom.id A.chain :=
    (congrArg₂ GlobalChain.Hom.comp (isNegation_curveNeg A).1 (isNegation_curveNeg A).1).trans
      (GlobalChain.Hom.id_comp _)
  refine RootedGlobalChain.Hom.ext' hc fun {D c} h h' => AddMonoidHom.ext fun x => ?_
  obtain rfl := RootedGlobalChain.eq_of_eq_lift_id h'
  refine (congrArg (fun g : A.rootPoint D ⟶ A.rootPoint D => g.root x)
    (RootedGlobalChain.Hom.comp_root _ _ h (eq_lift_curveNeg D) (eq_lift_curveNeg D))).trans ?_
  refine (SquareRootPoint.comp_root _ _ x).trans ?_
  refine ((congrArg _ (curveNeg_root _ x)).trans (curveNeg_root _ _)).trans ?_
  exact (neg_neg x).trans rfl

/-- It commutes with the maps of chains on the curve. -/
theorem curveNeg_naturality {A B : RootedGlobalChain.{u, u + 1} L} (φ : A ⟶ B) :
    curveNeg A ≫ φ = φ ≫ curveNeg B := by
  have hA : (RootedGlobalChain.Hom.comp (curveNeg A) φ).chain = φ.chain :=
    (congrArg (GlobalChain.Hom.comp · φ.chain) (isNegation_curveNeg A).1).trans
      (GlobalChain.Hom.id_comp _)
  have hB : (RootedGlobalChain.Hom.comp φ (curveNeg B)).chain = φ.chain :=
    (congrArg (GlobalChain.Hom.comp φ.chain) (isNegation_curveNeg B).1).trans
      (GlobalChain.Hom.comp_id _)
  refine RootedGlobalChain.Hom.ext' (hA.trans hB.symm) fun {D c} h h' =>
    AddMonoidHom.ext fun x => ?_
  have hD : D = c.lift φ.chain.operation :=
    h'.trans (congrArg (fun g : GlobalChain.Hom A.chain B.chain => c.lift g.operation) hB)
  refine ((congrArg (fun g : A.rootPoint D ⟶ B.rootPoint c => g.root x)
    (RootedGlobalChain.Hom.comp_root _ _ h (eq_lift_curveNeg D) hD)).trans
      (SquareRootPoint.comp_root _ _ x)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun g : A.rootPoint D ⟶ B.rootPoint c => g.root x)
    (RootedGlobalChain.Hom.comp_root _ _ h' hD (eq_lift_curveNeg c))).trans
      (SquareRootPoint.comp_root _ _ x)).symm
  exact ((congrArg _ (curveNeg_root _ x)).trans
    ((φ.root hD).root.map_neg x)).trans (curveNeg_root _ _).symm

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L}

/-- A map to discs does not see it: a ratio of two roots keeps its value. -/
theorem precomp_curveNeg (hχ : IsDetRatio χ) {A : RootedGlobalChain.{u, u + 1} L}
    {B : RootedColourChain.{u, u + 1} k H X} (f : RootedCrossChain χ A B) :
    f.precomp (curveNeg A) hχ = f := by
  have hn := isNegation_curveNeg A
  refine RootedCrossChain.ext' ((congrArg (fun g => f.chain.precomp g) hn.1).trans
    (CrossChain.precomp_id f.chain)) fun D u u' hu => ?_
  have e : ∀ {D c : GlobalCut A.chain.operation} (_ : D = c.lift (curveNeg A).chain.operation),
      D = c := fun {D c} h =>
    h.trans ((congrArg (fun g : GlobalChain.Hom A.chain A.chain => c.lift g.operation)
      hn.1).trans (Subtype.ext c.1.lift_id))
  have eb := e (f.chain.cutBefore_precomp (curveNeg A) D)
  have ea := e (f.chain.cutAfter_precomp (curveNeg A) D)
  have hneg : ∀ {D c : GlobalCut A.chain.operation} (h : D = c.lift (curveNeg A).chain.operation)
      (q : D = c) (x : A.rootModule D),
      RootedGlobalChain.Hom.rootMap (curveNeg A) h x = -A.rootCast q x := fun h q x =>
    (hn.2 h q x).trans (congrArg Neg.neg (RootedGlobalChain.castPoint_root q x))
  refine congrArg (f.root D) (transfer_eq _ _ fun x => ?_)
  refine (congrArg u' (hneg _ eb x)).trans ((map_neg u' _).trans ?_)
  exact (congrArg Neg.neg (hu eb ea x)).trans (hneg _ ea _).symm

variable (χ) (hχ : IsDetRatio χ)

/-- The natural change of the signs of all roots on the curve. -/
def curveSign : 𝟭 (HeckeChain χ hχ) ⟶ 𝟭 (HeckeChain χ hχ) where
  app c := match c with
    | .left A => (Collage.inclLeft (P := partMaps χ hχ)).map (curveNeg A)
    | .right B => 𝟙 (Collage.right B : HeckeChain χ hχ)
  naturality c d φ := by
    rcases c with A | B <;> rcases d with A' | B'
    · exact (curveNeg_naturality φ).symm
    · refine (Category.comp_id _).trans (Eq.symm ?_)
      rcases B' with B' | s
      · exact precomp_curveNeg hχ φ
      · have h : (RootedGlobalChain.toBase L).map (curveNeg A) = 𝟙 _ :=
          Prod.ext (congrArg (fun g : GlobalChain.Hom A.chain A.chain => g.operation)
              (isNegation_curveNeg A).1)
            (congrArg (fun g : GlobalChain.Hom A.chain A.chain => g.map)
              (isNegation_curveNeg A).1)
        change (RootedGlobalChain.toBase L).map (curveNeg A) ≫ _ = _
        rw [h]
        exact Category.id_comp _
    · exact PEmpty.elim φ
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- It is constant on operations and algebras. -/
theorem toBase_map_curveSign (c : HeckeChain χ hχ) :
    (HeckeChain.toBase χ hχ).map ((curveSign χ hχ).app c) = 𝟙 _ := by
  rcases c with A | B
  · exact Prod.ext (congrArg (fun g : GlobalChain.Hom A.chain A.chain => g.operation)
        (isNegation_curveNeg A).1)
      (congrArg (fun g : GlobalChain.Hom A.chain A.chain => g.map) (isNegation_curveNeg A).1)
  · exact (HeckeChain.toBase χ hχ).map_id _

/-- It squares to one. -/
theorem curveSign_comp_self (c : HeckeChain χ hχ) :
    (curveSign χ hχ).app c ≫ (curveSign χ hχ).app c = 𝟙 c := by
  rcases c with A | B
  · exact ((Collage.inclLeft (P := partMaps χ hχ)).map_comp _ _).symm.trans
      ((congrArg _ (curveNeg_comp_self A)).trans (CategoryTheory.Functor.map_id _ A))
  · exact Category.id_comp _

/-- The change of sign at a marked input of the chains over colours. -/
def colourSign (m : ℕ) : ∀ c : HeckeChain χ hχ, c ⟶ c
  | .left A => 𝟙 (Collage.left A : HeckeChain χ hχ)
  | .right (.inl B) =>
    (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight (P := partMaps χ hχ)).map (colourNeg B m)
  | .right (.inr s) => 𝟙 (Collage.right (.inr s) : HeckeChain χ hχ)

/-- It is constant on operations and algebras. -/
theorem toBase_map_colourSign (m : ℕ) (c : HeckeChain χ hχ) :
    (HeckeChain.toBase χ hχ).map (colourSign χ hχ m c) = 𝟙 _ := by
  rcases c with A | B | s
  · exact (HeckeChain.toBase χ hχ).map_id _
  · rfl
  · exact (HeckeChain.toBase χ hχ).map_id _

/-- It squares to one. -/
theorem colourSign_comp_self (m : ℕ) (c : HeckeChain χ hχ) :
    colourSign χ hχ m c ≫ colourSign χ hχ m c = 𝟙 c := by
  rcases c with A | B | s
  · exact Category.id_comp _
  · exact ((CategoryTheory.Sum.inl_ _ _ ⋙
      Collage.inclRight (P := partMaps χ hχ)).map_comp _ _).symm.trans
        ((congrArg _ (colourNeg_comp_self B m)).trans (CategoryTheory.Functor.map_id _ B))
  · exact Category.id_comp _

/-- It commutes with a map over an operation that carries the marked input to the marked one. -/
theorem colourSign_naturality {c d : HeckeChain χ hχ} (φ : c ⟶ d) {m m' : ℕ}
    (hc : ((HeckeChain.toBase χ hχ).obj c).1.root ∈
      Set.range (algebraEmbedding.toFun ((HeckeChain.toBase χ hχ).obj c).1.tgt))
    (hd : ((HeckeChain.toBase χ hχ).obj d).1.root ∈
      Set.range (algebraEmbedding.toFun ((HeckeChain.toBase χ hχ).obj d).1.tgt))
    (h : Carries ((HeckeChain.toBase χ hχ).map φ).1 m m') :
    colourSign χ hχ m c ≫ φ = φ ≫ colourSign χ hχ m' d := by
  obtain ⟨B, rfl⟩ := LanglandsSpectral.exists_colourChain_eq χ hχ c hc
  obtain ⟨C, rfl⟩ := LanglandsSpectral.exists_colourChain_eq χ hχ d hd
  let J := CategoryTheory.Sum.inl_ (RootedColourChain.{u, u + 1} k H X) (ScalarPoint k) ⋙
    Collage.inclRight (P := partMaps χ hχ)
  obtain ⟨g, rfl⟩ : ∃ g, J.map g = φ := ⟨φ.down, rfl⟩
  exact (J.map_comp _ _).symm.trans
    ((congrArg J.map (colourNeg_naturality g h)).trans (J.map_comp _ _))

end Curve

end LanglandsTheory.Hecke

end
