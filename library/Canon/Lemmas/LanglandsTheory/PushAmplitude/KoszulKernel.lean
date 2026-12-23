import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.PerfectCorepresentation
import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowTarget

/-!
# The kernel of the difference of the coordinates on a locus

Let `P : E ⥤ W` be exact and polynomial at an endomorphism `f` of `P O`, and `F` the fibre of `f`.
Then the arrows `F ⟶ P M` are the arrows `O ⟶ M`.  If `J : W ⥤ U` is exact with `P ⋙ J` an
equivalence, the arrow to `J F` is universal; if moreover `ι : W ⥤ S` is bijective on the arrows
out of `F`, the left adjoint of `P ⋙ ι` sends `ι (f)` to an endomorphism `D` of `N` whose fibre is
`O`.  If `f` dies under a conservative functor, `D` is locally nilpotent on compact objects.

## Main results

* `LanglandsTheory.bijective_comp_map_of_polynomialAt`: arrows out of the fibre.
* `LanglandsTheory.bijective_comp_map_slice`: universality at the slice.
* `LanglandsTheory.exists_kernel_triangle`: the triangle.
* `LanglandsTheory.exists_comp_pow_eq_zero`: local nilpotence.
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated
open scoped ZeroObject
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactLocalizing

namespace LanglandsTheory

section Fibre

variable {E W : Type*} [Category* E] [Category* W] [Preadditive E] [Preadditive W]
  [HasShift E ℤ] [HasZeroObject W] [HasShift W ℤ] [∀ n : ℤ, (shiftFunctor W n).Additive]
  [Pretriangulated W] {P : E ⥤ W} [P.Additive] [P.CommShift ℤ] {O : E} {f : End (P.obj O)}

omit [HasShift E ℤ] [HasZeroObject W] [HasShift W ℤ] [∀ n : ℤ, (shiftFunctor W n).Additive]
  [Pretriangulated W] [P.CommShift ℤ] in
/-- Composition with the generator is injective on polynomials. -/
theorem eq_zero_of_comp_polynomialAt (hP : P.PolynomialAt f) {M : E}
    {g : P.obj O ⟶ P.obj M} (hg : (f : P.obj O ⟶ P.obj O) ≫ g = 0) : g = 0 := by
  obtain ⟨p, rfl⟩ := (hP.bijective M).2 g
  have h := P.polynomialHom_mapDomain_add f 1 p
  rw [pow_one, hg, ← map_zero (P.polynomialHom f M)] at h
  rw [Finsupp.mapDomain_injective (add_left_injective 1)
    (((hP.bijective M).1 h).trans Finsupp.mapDomain_zero.symm), map_zero]

variable {F : W} {c : F ⟶ P.obj O} {δ : P.obj O ⟶ F⟦(1 : ℤ)⟧}

/-- **The arrows out of the fibre of a polynomial generator are the constants.** -/
theorem bijective_comp_map_of_polynomialAt (hP : P.PolynomialAt f)
    (hT : Triangle.mk c f δ ∈ distTriang W) (M : E) :
    Function.Bijective fun a : O ⟶ M => c ≫ P.map a := by
  have hcf : c ≫ (f : P.obj O ⟶ P.obj O) = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun g => ?_⟩
  · dsimp only at hab
    have h0 : c ≫ P.map (a - b) = 0 := by
      rw [P.map_sub, Preadditive.comp_sub, hab, sub_self]
    generalize a - b = d at h0
    obtain ⟨g, hg⟩ : ∃ g, P.map d = (f : P.obj O ⟶ P.obj O) ≫ g :=
      Triangle.yoneda_exact₂ _ hT (P.map d) h0
    obtain ⟨p, rfl⟩ := (hP.bijective M).2 g
    have h := P.polynomialHom_mapDomain_add f 1 p
    rw [pow_one, ← hg] at h
    have hs : P.polynomialHom f M (Finsupp.single 0 d) = P.map d := by
      rw [P.polynomialHom_single, pow_zero, End.one_def, id_comp]
    have := DFunLike.congr_fun ((hP.bijective M).1 (h.trans hs.symm)) 0
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.single_eq_same] at this
    exact this.symm
  · have hR := rot_of_distTriang _ (rot_of_distTriang _ hT)
    have hδ : (δ ≫ (shiftFunctor W (1 : ℤ)).map g) ≫ (P.commShiftIso (1 : ℤ)).inv.app M = 0 := by
      refine eq_zero_of_comp_polynomialAt hP ?_
      have h0 : (f : P.obj O ⟶ P.obj O) ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
      rw [← assoc, reassoc_of% h0]
      simp
    have hδ' : δ ≫ g⟦(1 : ℤ)⟧' = 0 := by
      rw [← cancel_mono ((P.commShiftIso (1 : ℤ)).inv.app M), hδ, zero_comp]
    obtain ⟨g', hg'⟩ : ∃ g', g⟦(1 : ℤ)⟧' = (-(shiftFunctor W (1 : ℤ)).map c) ≫ g' :=
      Triangle.yoneda_exact₂ _ hR _ hδ'
    obtain ⟨g'', rfl⟩ := (shiftFunctor W (1 : ℤ)).map_surjective g'
    have hgc : g = c ≫ (-g'') := (shiftFunctor W (1 : ℤ)).map_injective (by
      rw [hg', Functor.map_comp, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg])
    obtain ⟨p, hp⟩ := (hP.bijective M).2 (-g'')
    rw [hgc, ← hp]
    clear hp hgc
    induction p using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by dsimp only at *; rw [P.map_add, Preadditive.comp_add, ha, hb, map_add,
        Preadditive.comp_add]⟩
    | single i a =>
      rw [P.polynomialHom_single]
      cases i with
      | zero => exact ⟨a, by rw [pow_zero, End.one_def, id_comp]⟩
      | succ i =>
        exact ⟨0, by rw [pow_succ, End.mul_def, assoc, reassoc_of% hcf]; simp⟩

end Fibre

section Slice

variable {E W U : Type*} [Category* E] [Category* W] [Category* U]
  [Preadditive E] [Preadditive W] [Preadditive U] [HasShift E ℤ]
  [HasZeroObject W] [HasShift W ℤ] [∀ n : ℤ, (shiftFunctor W n).Additive] [Pretriangulated W]
  [HasZeroObject U] [HasShift U ℤ] [∀ n : ℤ, (shiftFunctor U n).Additive] [Pretriangulated U]
  {P : E ⥤ W} [P.Additive] [P.CommShift ℤ] {J : W ⥤ U} [J.CommShift ℤ] [J.IsTriangulated]
  [(P ⋙ J).IsEquivalence] [HasCoproducts.{w} W] [HasCoproducts.{w} U] [LocallySmall.{w} W]
  [∀ K : Type w, PreservesColimitsOfShape (Discrete K) J] [CategoryTheory.IsTriangulated W]
  {O : E} {f : End (P.obj O)} {F : W} {c : F ⟶ P.obj O} {δ : P.obj O ⟶ F⟦(1 : ℤ)⟧}

/-- **The fibre of a polynomial generator is universal at a slice.** -/
theorem bijective_comp_map_slice (hP : P.PolynomialAt f)
    (hT : Triangle.mk c f δ ∈ distTriang W) {O' : U} (u : O' ⟶ J.obj F)
    [IsIso (u ≫ J.map c)]
    (hcW : CompactThick.factorsFiniteSums.{w} W (P.obj O))
    (hcU : CompactThick.factorsFiniteSums.{w} U O')
    (hgen : ∀ X : W, (∀ (n : ℤ) (g : (P.obj O)⟦n⟧ ⟶ X), g = 0) → IsZero X) (Y : W) :
    Function.Bijective fun ψ : F ⟶ Y => u ≫ J.map ψ := by
  have hF : CompactThick.factorsFiniteSums.{w} W F :=
    (CompactThick.factorsFiniteSums.{w} W).ext_of_isTriangulatedClosed₁ _ hT hcW hcW
  have hPM : ∀ M : E, Function.Bijective fun ψ : F ⟶ P.obj M => u ≫ J.map ψ := fun M => by
    refine (Function.Bijective.of_comp_iff _ (bijective_comp_map_of_polynomialAt hP hT M)).1 ?_
    have e : (fun ψ : F ⟶ P.obj M => u ≫ J.map ψ) ∘ (fun a : O ⟶ M => c ≫ P.map a) =
        (fun g => (u ≫ J.map c) ≫ g) ∘ fun a : O ⟶ M => (P ⋙ J).map a := funext fun a => by
      simp
    rw [e]
    exact (asIso (u ≫ J.map c)).symm.homFromEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful (P ⋙ J)).map_bijective _ _)
  have := J.prop_universalAt_sigma u hcU hF
  exact J.bijective_comp_map_of_universalAt u
    (prop_of_compact_generators (J.universalAt u) (fun _ : PUnit.{w + 1} => P.obj O)
      (fun _ n => finitelySupported_of_factorsFiniteSums
        ((CompactThick.factorsFiniteSums.{w} W).le_shift n _ hcW))
      (fun _ n => Functor.bijective_comp_map_of_iso ((P.commShiftIso n).app O) (hPM (O⟦n⟧)))
      (fun X hX => hgen X (hX PUnit.unit)) Y)

end Slice

section Kernel

variable {E W S : Type*} [Category* E] [Category* W] [Category* S]
  [Preadditive E] [Preadditive W] [Preadditive S]
  [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  [HasZeroObject W] [HasShift W ℤ] [∀ n : ℤ, (shiftFunctor W n).Additive] [Pretriangulated W]
  [HasZeroObject S] [HasShift S ℤ] [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {P : E ⥤ W} [P.Additive] [P.CommShift ℤ] {ι : W ⥤ S} [ι.CommShift ℤ] [ι.IsTriangulated]
  {O : E} {f : End (P.obj O)} {F : W} {c : F ⟶ P.obj O} {δ : P.obj O ⟶ F⟦(1 : ℤ)⟧}
  {L : S ⥤ E} [L.CommShift ℤ] [L.IsTriangulated]

/-- **The kernel of the transported generator is the coefficient object.** -/
theorem exists_kernel_triangle (adj : L ⊣ P ⋙ ι) (hP : P.PolynomialAt f)
    (hT : Triangle.mk c f δ ∈ distTriang W)
    (hι : ∀ Y : W, Function.Bijective fun ψ : F ⟶ Y => ι.map ψ)
    {N : E} (ν : ι.obj (P.obj O) ⟶ ι.obj (P.obj N))
    (hν : (P ⋙ ι).IsUniversalArrowTo ν) (D : N ⟶ N)
    (hD : ν ≫ ι.map (P.map D) = ι.map f ≫ ν) :
    ∃ (η : O ⟶ N) (δ' : N ⟶ O⟦(1 : ℤ)⟧), Triangle.mk η D δ' ∈ distTriang E := by
  let w : ι.obj F ⟶ (P ⋙ ι).obj O := ι.map c
  have hw : (P ⋙ ι).IsUniversalArrowTo w := fun M => by
    have e : (fun a : O ⟶ M => w ≫ (P ⋙ ι).map a) =
        (fun ψ : F ⟶ P.obj M => ι.map ψ) ∘ fun a : O ⟶ M => c ≫ P.map a := funext fun a => by
      simp [w]
    rw [e]
    exact (hι _).comp (bijective_comp_map_of_polynomialAt hP hT M)
  -- the transposes are invertible
  let a : L.obj (ι.obj F) ⟶ O := (adj.homEquiv _ _).symm w
  let b : L.obj (ι.obj (P.obj O)) ⟶ N := (adj.homEquiv _ _).symm ν
  have hiso : ∀ {X : S} {M : E} (η : X ⟶ (P ⋙ ι).obj M), (P ⋙ ι).IsUniversalArrowTo η →
      IsIso ((adj.homEquiv _ _).symm η) := fun {X M} η hη => by
    obtain ⟨g, hg⟩ := (hη (L.obj X)).2 (adj.unit.app X)
    dsimp only at hg
    have h₁ : adj.unit.app X ≫ (P ⋙ ι).map ((adj.homEquiv _ _).symm η) = η :=
      (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    refine ⟨g, (adj.homEquiv _ _).injective ?_, (hη M).1 ?_⟩
    · rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_comp, ← assoc, h₁, hg,
        CategoryTheory.Functor.map_id]
      exact (comp_id _).symm
    · dsimp only
      rw [Functor.map_comp, ← assoc, hg, h₁, CategoryTheory.Functor.map_id]
      exact (comp_id _).symm
  have : IsIso a := hiso w hw
  have : IsIso b := hiso ν hν
  have hD' : L.map (ι.map f) ≫ b = b ≫ D := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
    exact hD.symm)
  have hLT := L.map_distinguished _ (ι.map_distinguished _ hT)
  let δ₀ := ((ι.mapTriangle ⋙ L.mapTriangle).obj (Triangle.mk c f δ)).mor₃
  refine ⟨inv a ≫ L.map (ι.map c) ≫ b, inv b ≫ δ₀ ≫ (shiftFunctor E (1 : ℤ)).map a,
    isomorphic_distinguished _ hLT _ (Triangle.isoMk _ _ (asIso a).symm (asIso b).symm
      (asIso b).symm ?_ ?_ ?_)⟩
  · change (inv a ≫ L.map (ι.map c) ≫ b) ≫ inv b = inv a ≫ L.map (ι.map c)
    simp
  · change D ≫ inv b = inv b ≫ L.map (ι.map f)
    rw [IsIso.comp_inv_eq, assoc, hD', IsIso.inv_hom_id_assoc]
  · change (inv b ≫ δ₀ ≫ (shiftFunctor E (1 : ℤ)).map a) ≫ (inv a)⟦(1 : ℤ)⟧' = inv b ≫ δ₀
    rw [assoc]
    refine congrArg (inv b ≫ ·) ((assoc _ _ _).trans ?_)
    refine (congrArg (δ₀ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (IsIso.hom_inv_id a)).trans ((shiftFunctor E (1 : ℤ)).map_id _)))).trans ?_
    exact comp_id δ₀

end Kernel

section Nilpotent

variable {S E : Type*} [Category* S] [Category* E] [Preadditive S] [Preadditive E]
  [HasCoproducts.{w} S] [HasCoproducts.{w} E]

/-- One minus the shift of a constant sequence is carried to that of its image. -/
theorem sigmaComparison_map_oneSubShift (L : S ⥤ E) [L.Additive] (X : S) (t : X ⟶ X) :
    sigmaComparison L (fun _ : ULift.{w} ℕ => X) ≫
        L.map (oneSubShift.{w} (fun _ => X) fun _ => t) =
      oneSubShift.{w} (fun _ => L.obj X) (fun _ => L.map t) ≫
        sigmaComparison L (fun _ : ULift.{w} ℕ => X) := by
  refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
  rw [← assoc, ← assoc]
  erw [ι_comp_sigmaComparison, ι_oneSubShift (fun _ => L.obj X) (fun _ => L.map t) n]
  rw [← L.map_comp]
  erw [ι_oneSubShift (fun _ => X) (fun _ => t) n]
  rw [L.map_sub, L.map_comp, Preadditive.sub_comp, assoc]
  erw [ι_comp_sigmaComparison, ι_comp_sigmaComparison]

/-- One minus the shift is invertible on a zero sequence. -/
theorem isIso_oneSubShift_zero (X : S) :
    IsIso (oneSubShift.{w} (fun _ => X) fun _ => (0 : X ⟶ X)) := by
  have h : oneSubShift.{w} (fun _ => X) (fun _ => (0 : X ⟶ X)) = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    erw [ι_oneSubShift (fun _ => X) (fun _ => (0 : X ⟶ X)) n]
    rw [zero_comp, sub_zero]
    exact (comp_id _).symm
  rw [h]
  infer_instance

/-- One minus the shift is invertible where it is after a functor that reflects this, and then
after every functor that preserves coproducts. -/
theorem isIso_oneSubShift_map (L : S ⥤ E) [L.Additive]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) L] (X : S) (t : X ⟶ X) :
    IsIso (L.map (oneSubShift.{w} (fun _ => X) fun _ => t)) ↔
      IsIso (oneSubShift.{w} (fun _ => L.obj X) fun _ => L.map t) := by
  have h := sigmaComparison_map_oneSubShift.{w} L X t
  constructor <;> intro _
  · have : IsIso (oneSubShift.{w} (fun _ => L.obj X) (fun _ => L.map t) ≫
        sigmaComparison L (fun _ : ULift.{w} ℕ => X)) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (sigmaComparison L fun _ : ULift.{w} ℕ => X)
  · have : IsIso (sigmaComparison L (fun _ : ULift.{w} ℕ => X) ≫
        L.map (oneSubShift.{w} (fun _ => X) fun _ => t)) := h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (sigmaComparison L fun _ : ULift.{w} ℕ => X) _

/-- **Local nilpotence**: if one minus the shift is invertible, every arrow out of a compact
object is killed by a power. -/
theorem exists_comp_pow_eq_zero {N : S} (D : End N)
    [IsIso (oneSubShift.{w} (fun _ => N) fun _ => (D : N ⟶ N))] {G : S}
    (hG : finitelySupported.{w} S G) (x : G ⟶ N) :
    ∃ m : ℕ, x ≫ (D ^ m : End N) = 0 := by
  classical
  let T := fun _ : ULift.{w} ℕ => N
  let φ := oneSubShift.{w} (fun _ => N) fun _ => (D : N ⟶ N)
  obtain ⟨y, hy⟩ : ∃ y : G ⟶ ∐ T, y ≫ φ = x ≫ Sigma.ι T ⟨0⟩ :=
    ⟨(x ≫ Sigma.ι T ⟨0⟩) ≫ inv φ, by simp [φ]⟩
  obtain ⟨s, hs⟩ := hG T y
  have hk : ∀ m : ℕ, y ≫ proj T ⟨m⟩ = x ≫ (D ^ m : End N) := by
    intro m
    induction m with
    | zero =>
      rw [← oneSubShift_proj_zero (fun _ => N) fun _ => (D : N ⟶ N), ← assoc, hy, assoc,
        ι_proj_self, pow_zero, End.one_def]
    | succ m ih =>
      have h : (y ≫ φ) ≫ proj T ⟨m + 1⟩ = (x ≫ Sigma.ι T ⟨0⟩) ≫ proj T ⟨m + 1⟩ := by rw [hy]
      rw [assoc y φ, oneSubShift_proj_succ, Preadditive.comp_sub, assoc x,
        ι_proj_of_ne _ (fun e => m.succ_ne_zero (congrArg ULift.down e).symm), comp_zero,
        sub_eq_zero] at h
      rw [h, ← assoc, ih, assoc, pow_succ', End.mul_def]
  refine ⟨s.sup ULift.down + 1, ?_⟩
  rw [← hk, hs, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [assoc, ι_proj_of_ne _ (fun e => ?_), comp_zero]
  have := Finset.le_sup (f := ULift.down) hj
  have e' : j.down = s.sup ULift.down + 1 := congrArg ULift.down e
  omega

end Nilpotent

end LanglandsTheory

end
