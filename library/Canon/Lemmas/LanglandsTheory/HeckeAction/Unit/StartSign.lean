import Canon.Lemmas.LanglandsTheory.Hecke.ChainSigns

/-!
# The sign of the root before all modifications

A chain with roots on the curve has a root at every cut.  Changing the sign of the root at the
cuts at which no modification has been made is natural in the maps of chains along which these
cuts correspond.  It disappears along the maps to parts under which every cut comes after some
modification, it is the change of all signs along those under which no cut does, and a map to
discs with one modification turns it into the change of sign at that modification.

## Main definitions and results

* `LanglandsTheory.cutNeg`, `LanglandsTheory.cutNeg_naturality`: the signs at a set of cuts.
* `LanglandsTheory.startNeg`: the sign at the cuts before all modifications.
* `LanglandsTheory.startSign`: the sign, on the chains over all kinds of outputs.
* `LanglandsTheory.precomp_startNeg`: **on discs it is the sign of the modification**.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

open Classical in
/-- A root with its sign changed when a proposition holds. -/
def rootNegIf (P : Prop) (R : SquareRootPoint L) : R ⟶ R :=
  if P then (gerbeNeg L).hom.app R else 𝟙 R

omit [IsProper X.hom] in
theorem rootNegIf_pos {P : Prop} (h : P) (R : SquareRootPoint L) :
    rootNegIf P R = (gerbeNeg L).hom.app R :=
  if_pos h

omit [IsProper X.hom] in
theorem rootNegIf_neg {P : Prop} (h : ¬ P) (R : SquareRootPoint L) : rootNegIf P R = 𝟙 R :=
  if_neg h

omit [IsProper X.hom] in
theorem rootNegIf_point (P : Prop) (R : SquareRootPoint L) :
    (rootNegIf P R).point = 𝟙 R.point := by
  by_cases h : P
  · exact congrArg SquareRootPoint.Hom.point (rootNegIf_pos h R)
  · exact congrArg SquareRootPoint.Hom.point (rootNegIf_neg h R)

/-- The change of the signs of the roots at a set of cuts. -/
def cutNeg (A : RootedGlobalChain.{u, u + 1} L) (P : GlobalCut A.chain.operation → Prop) :
    A ⟶ A where
  chain := GlobalChain.Hom.id A.chain
  root {D _} h := rootNegIf (P D) (A.rootPoint D) ≫
    RootedGlobalChain.castPoint (RootedGlobalChain.eq_of_eq_lift_id h)
  root_point {D c} h := by
    refine (SquareRootPoint.comp_point _ _).trans ?_
    rw [RootedGlobalChain.castPoint_point (RootedGlobalChain.eq_of_eq_lift_id h)
      (congrArg Subtype.val h).le, rootNegIf_point]
    exact Category.id_comp _

variable {A B : RootedGlobalChain.{u, u + 1} L} {P : GlobalCut A.chain.operation → Prop}

/-- Every cut lifts to itself. -/
theorem eq_lift_cutNeg (D : GlobalCut A.chain.operation) :
    D = D.lift (cutNeg A P).chain.operation :=
  (Subtype.ext D.1.lift_id).symm

/-- At a cut of the set it changes the sign. -/
theorem cutNeg_root_pos {D : GlobalCut A.chain.operation}
    (h : D = D.lift (cutNeg A P).chain.operation) (hD : P D) (x : A.root D) :
    ((cutNeg A P).root h).root x = -x := by
  change (rootNegIf (P D) (A.rootPoint D) ≫ RootedGlobalChain.castPoint
    (RootedGlobalChain.eq_of_eq_lift_id h)).root x = _
  rw [rootNegIf_pos hD]
  rfl

/-- At the other cuts it does nothing. -/
theorem cutNeg_root_neg {D : GlobalCut A.chain.operation}
    (h : D = D.lift (cutNeg A P).chain.operation) (hD : ¬ P D) (x : A.root D) :
    ((cutNeg A P).root h).root x = x := by
  change (rootNegIf (P D) (A.rootPoint D) ≫ RootedGlobalChain.castPoint
    (RootedGlobalChain.eq_of_eq_lift_id h)).root x = _
  rw [rootNegIf_neg hD]
  rfl

/-- **Naturality**: it commutes with a map along which the sets of cuts correspond. -/
theorem cutNeg_naturality {Q : GlobalCut B.chain.operation → Prop} (φ : A ⟶ B)
    (h : ∀ c : GlobalCut B.chain.operation, P (c.lift φ.chain.operation) ↔ Q c) :
    cutNeg A P ≫ φ = φ ≫ cutNeg B Q := by
  have hA : (RootedGlobalChain.Hom.comp (cutNeg A P) φ).chain = φ.chain :=
    GlobalChain.Hom.id_comp _
  have hB : (RootedGlobalChain.Hom.comp φ (cutNeg B Q)).chain = φ.chain :=
    GlobalChain.Hom.comp_id _
  refine RootedGlobalChain.Hom.ext' (hA.trans hB.symm) fun {D c} h₁ h₂ =>
    AddMonoidHom.ext fun x => ?_
  have hD : D = c.lift φ.chain.operation :=
    h₂.trans (congrArg (fun g : GlobalChain.Hom A.chain B.chain => c.lift g.operation) hB)
  refine ((congrArg (fun g : A.rootPoint D ⟶ B.rootPoint c => g.root x)
    (RootedGlobalChain.Hom.comp_root _ _ h₁ (eq_lift_cutNeg D) hD)).trans
      (SquareRootPoint.comp_root _ _ x)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun g : A.rootPoint D ⟶ B.rootPoint c => g.root x)
    (RootedGlobalChain.Hom.comp_root _ _ h₂ hD (eq_lift_cutNeg c))).trans
      (SquareRootPoint.comp_root _ _ x)).symm
  by_cases hc : Q c
  · exact ((congrArg _ (cutNeg_root_pos _ (hD.symm ▸ (h c).2 hc) x)).trans
      ((φ.root hD).root.map_neg x)).trans (cutNeg_root_pos _ hc _).symm
  · exact (congrArg _ (cutNeg_root_neg _ (fun p => hc ((h c).1 (hD ▸ p))) x)).trans
      (cutNeg_root_neg _ hc _).symm

/-- It squares to one. -/
theorem cutNeg_comp_self : cutNeg A P ≫ cutNeg A P = 𝟙 A := by
  refine RootedGlobalChain.Hom.ext' (GlobalChain.Hom.id_comp _) fun {D c} h h' =>
    AddMonoidHom.ext fun x => ?_
  obtain rfl := RootedGlobalChain.eq_of_eq_lift_id h'
  refine (congrArg (fun g : A.rootPoint D ⟶ A.rootPoint D => g.root x)
    (RootedGlobalChain.Hom.comp_root _ _ h (eq_lift_cutNeg D) (eq_lift_cutNeg D))).trans ?_
  refine (SquareRootPoint.comp_root _ _ x).trans ?_
  by_cases hD : P D
  · exact ((congrArg _ (cutNeg_root_pos _ hD x)).trans (cutNeg_root_pos _ hD _)).trans
      ((neg_neg x).trans rfl)
  · exact ((congrArg _ (cutNeg_root_neg _ hD x)).trans (cutNeg_root_neg _ hD _)).trans rfl

/-- At no cut it is the identity. -/
theorem cutNeg_eq_id (h : ∀ c, ¬ P c) : cutNeg A P = 𝟙 A := by
  refine RootedGlobalChain.Hom.ext' rfl fun {D c} h₁ h₂ => AddMonoidHom.ext fun x => ?_
  obtain rfl := RootedGlobalChain.eq_of_eq_lift_id h₂
  exact (cutNeg_root_neg h₁ (h D) x).trans rfl

/-- At all cuts it is the change of all signs. -/
theorem cutNeg_eq_curveNeg (h : ∀ c, P c) : cutNeg A P = Hecke.curveNeg A := by
  refine Hecke.eq_curveNeg_of_isNegation ⟨rfl, fun {D c} h₁ e x => ?_⟩
  subst e
  exact cutNeg_root_pos h₁ (h D) x

/-- The change of the sign of the roots at the cuts before all modifications. -/
def startNeg (A : RootedGlobalChain.{u, u + 1} L) : A ⟶ A :=
  cutNeg A fun c => c.1.inputs = ∅

/-- It squares to one. -/
theorem startNeg_comp_self (A : RootedGlobalChain.{u, u + 1} L) :
    startNeg A ≫ startNeg A = 𝟙 A :=
  cutNeg_comp_self

/-- It disappears along a map under which every cut comes after some modification. -/
theorem startNeg_comp_of_nonempty (φ : A ⟶ B)
    (h : ∀ c : GlobalCut B.chain.operation, (c.lift φ.chain.operation).1.inputs ≠ ∅) :
    startNeg A ≫ φ = φ := by
  rw [startNeg, cutNeg_naturality (Q := fun _ => False) φ fun c => iff_of_false (h c) not_false,
    cutNeg_eq_id fun _ => not_false, Category.comp_id]

/-- It becomes the change of all signs along a map under which every cut comes before the
modifications. -/
theorem startNeg_comp_of_empty (φ : A ⟶ B)
    (h : ∀ c : GlobalCut B.chain.operation, (c.lift φ.chain.operation).1.inputs = ∅) :
    startNeg A ≫ φ = φ ≫ Hecke.curveNeg B := by
  rw [startNeg, cutNeg_naturality (Q := fun _ => True) φ fun c => iff_of_true (h c) trivial,
    cutNeg_eq_curveNeg fun _ => trivial]

/-- Along an identification of operations the cuts before all modifications correspond. -/
theorem lift_inputs_eq_empty_iff {ρ ρ' : ModuleOperation.{u + 1}} (f : ρ ⟶ ρ') (e : ρ = ρ')
    (hf : f = eqToHom e) (c : GlobalCut ρ') :
    (c.lift f).1.inputs = ∅ ↔ c.1.inputs = ∅ := by
  subst e hf
  rw [show c.lift (eqToHom rfl) = c from Subtype.ext c.1.lift_id]

/-- With one input, the cut before a run comes before all modifications. -/
theorem cutBefore_inputs {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
    (f : CrossChain A.chain B) [Subsingleton (Fin A.chain.operation.src.points.index.card)]
    (D : RootSet B.chain.operation) : (f.cutBefore D).1.inputs = ∅ := by
  obtain ⟨τ, b, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := b
  dsimp only at e
  subst e
  refine Set.eq_empty_of_forall_notMem ?_
  rintro a (⟨-, a', ⟨hn, b, hb, -⟩, ha, -⟩ | ⟨-, c, -, h⟩)
  · obtain ⟨a₂, ha₂, -⟩ := f.operation.pre.points.exists_eq_label b (D.subset_heckeInputs hb).1 0
    obtain rfl := Subsingleton.elim a₂ a
    exact hn (Option.some_injective _ (ha.symm.trans ha₂) ▸ hb)
  · obtain rfl := Subsingleton.elim a c
    exact A.chain.operation.hom.before_irrefl _ h

/-- The cut after a run comes after some modification. -/
theorem cutAfter_inputs {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
    (f : CrossChain A.chain B) (D : RootSet B.chain.operation) :
    (f.cutAfter D).1.inputs ≠ ∅ := by
  obtain ⟨τ, b, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := b
  dsimp only at e
  subst e
  obtain ⟨b, hb⟩ := D.nonempty
  obtain ⟨a, ha, -, hk, -⟩ := f.operation.pre.points.exists_eq_label b (D.subset_heckeInputs hb).1 0
  exact Set.Nonempty.ne_empty
    ⟨a, Or.inl ⟨hk, b, Or.inr hb, ha, (D.subset_heckeInputs hb).2⟩⟩

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L}

/-- **On discs the sign before all modifications is the sign of the modification**: over a single
input a map to discs turns it into the sign at the input that all runs contain. -/
theorem precomp_startNeg (hχ : IsDetRatio χ) {B : RootedColourChain.{u, u + 1} k H X}
    (f : RootedCrossChain χ A B) [Subsingleton (Fin A.chain.operation.src.points.index.card)]
    {m : ℕ} (hm : ∀ D : RootSet B.point.chain.operation, Hecke.HasMark D m) :
    f.precomp (startNeg A) hχ = f.postcomp hχ (Hecke.colourNeg B m) := by
  have hs : (startNeg A).chain = GlobalChain.Hom.id A.chain := rfl
  have hn : RootedColourChain.Hom.colourChain (Hecke.colourNeg B m) = 𝟙 B.colourChain := rfl
  have h₁ := (congrArg (fun g => f.chain.precomp g) hs).trans (CrossChain.precomp_id f.chain)
  have h₂ := (congrArg (fun g => f.chain.postcomp g) hn).trans (CrossChain.postcomp_id f.chain)
  have hc : (f.precomp (startNeg A) hχ).chain = (f.postcomp hχ (Hecke.colourNeg B m)).chain := by
    with_reducible exact h₁.trans h₂.symm
  refine RootedCrossChain.ext' hc fun D u u' hu => ?_
  have hD : RootSet.IsComap (ChainPoint.Hom.operation
      (RootedColourChain.Hom.colourChain (Hecke.colourNeg B m)).chain) D D :=
    RootSet.isComap_id_iff.2 rfl
  have eb := RootedGlobalChain.eq_of_eq_lift_id (f.chain.cutBefore_precomp (startNeg A) D)
  have ea := RootedGlobalChain.eq_of_eq_lift_id (f.chain.cutAfter_precomp (startNeg A) D)
  refine Eq.trans ?_ (((f.postcomp_root hχ _ hD u').trans
    (Hecke.markNeg_root_pos hD (hm D) _)).trans (map_neg (f.root D) _).symm).symm
  refine congrArg (f.root D) (transfer_eq _ _ fun x => ?_)
  have hb : ∀ {E : GlobalCut A.chain.operation}
      (h : E = (f.chain.cutBefore D).lift (startNeg A).chain.operation)
      (q : E = f.chain.cutBefore D) (y : A.rootModule E),
      RootedGlobalChain.Hom.rootMap (startNeg A) h y = -A.rootCast q y := fun h q y => by
    subst q
    exact cutNeg_root_pos h (cutBefore_inputs f.chain D) y
  have ha : ∀ {E : GlobalCut A.chain.operation}
      (h : E = (f.chain.cutAfter D).lift (startNeg A).chain.operation)
      (q : E = f.chain.cutAfter D) (y : A.rootModule E),
      RootedGlobalChain.Hom.rootMap (startNeg A) h y = A.rootCast q y := fun h q y => by
    subst q
    exact cutNeg_root_neg h (cutAfter_inputs f.chain D) y
  rw [hb _ eb x, ha _ ea (u x), LinearMap.neg_apply, map_neg, neg_neg,
    CrossChain.pullRatio_apply, RootedGlobalChain.rootCast_rootCast]
  exact A.rootCast_congr
    (hu (congrArg (fun c => CrossChain.cutBefore c D) hc)
      (congrArg (fun c => CrossChain.cutAfter c D) hc)) rfl _ ea _ x

variable (χ) (hχ : IsDetRatio χ)

/-- The change of sign before all modifications, on the chains over all kinds of outputs. -/
def startSign : ∀ c : HeckeChain χ hχ, c ⟶ c
  | .left A => (Collage.inclLeft (P := partMaps χ hχ)).map (startNeg A)
  | .right B => 𝟙 (Collage.right B : HeckeChain χ hχ)

/-- It is constant on operations and algebras. -/
theorem toBase_map_startSign (c : HeckeChain χ hχ) :
    (HeckeChain.toBase χ hχ).map (startSign χ hχ c) = 𝟙 _ := by
  rcases c with A | B
  · rfl
  · exact (HeckeChain.toBase χ hχ).map_id _

/-- It squares to one. -/
theorem startSign_comp_self (c : HeckeChain χ hχ) :
    startSign χ hχ c ≫ startSign χ hχ c = 𝟙 c := by
  rcases c with A | B
  · exact ((Collage.inclLeft (P := partMaps χ hχ)).map_comp _ _).symm.trans
      ((congrArg _ (startNeg_comp_self A)).trans (CategoryTheory.Functor.map_id _ A))
  · exact Category.id_comp _

end LanglandsTheory

end
