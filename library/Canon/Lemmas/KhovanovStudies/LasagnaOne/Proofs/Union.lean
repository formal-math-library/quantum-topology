/-
Chains of foams with one pigment under putting diagrams side by side.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.Homology
import Canon.Lemmas.FurtherProofs.SplitProduct.JointStates
import Canon.Lemmas.FurtherProofs.SplitProduct.Unions
import Canon.FoamCategories.Ball.Proofs.LocalMaps

/-!
# Foams side by side with one pigment

The number of the chain of a thin foam into the oriented resolution is the constant term of its
decorations with the sign whose exponent is half of the Euler characteristic with the circles.
Euler characteristics, circles and writhes of diagrams side by side add, so split products
multiply numbers, with no sign.

## Main definitions

* `KhovanovStudies.LasagnaOne.foamNumber F`: the number of a foam into a web.

## Main results

* `KhovanovStudies.LasagnaOne.rootLevel_union`
* `KhovanovStudies.LasagnaOne.homValue_isSplitProduct`
-/

noncomputable section

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat TensorProduct
open scoped DirectSum
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.OnePigment
open FurtherProofs.SplitProduct

namespace KhovanovStudies.LasagnaOne

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The circles of two webs in the two half planes add. -/
theorem circlesOf_webUnion {Γ Δ Θ : PlaneWeb} (V : WebUnion Γ Δ Θ) :
    Θ.circlesOf Finset.univ = Γ.circlesOf Finset.univ + Δ.circlesOf Finset.univ := by
  let R : ∀ Γ : PlaneWeb, ↥(Finset.univ : Finset (Fin Γ.numEdges)) →
      ↥(Finset.univ : Finset (Fin Γ.numEdges)) → Prop := fun Γ e e' =>
    ∃ p, (Γ.tail e.1 = p ∨ Γ.head e.1 = p) ∧ (Γ.tail e'.1 = p ∨ Γ.head e'.1 = p)
  let inΘ : Fin Γ.numEdges ⊕ Fin Δ.numEdges → Quot (R Θ) := fun x =>
    Quot.mk _ ⟨V.edge x, Finset.mem_univ _⟩
  let toParts : Fin Γ.numEdges ⊕ Fin Δ.numEdges → Quot (R Γ) ⊕ Quot (R Δ) :=
    Sum.map (fun e => Quot.mk _ ⟨e, Finset.mem_univ _⟩) fun e => Quot.mk _ ⟨e, Finset.mem_univ _⟩
  have hmeet : ∀ x y, R Θ ⟨V.edge x, Finset.mem_univ _⟩ ⟨V.edge y, Finset.mem_univ _⟩ →
      toParts x = toParts y := by
    rintro x y ⟨p, hx, hy⟩
    simp only [V.tail_eq, V.head_eq] at hx hy
    rcases x with a | a <;> rcases y with b | b <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hx hy
    · exact congrArg Sum.inl (Quot.sound ⟨p, hx, hy⟩)
    · rcases hx with rfl | rfl <;> rcases hy with e | e <;>
        (have h := congrArg Prod.fst e
         linarith [(V.left a).1, (V.left a).2, (V.right b).1, (V.right b).2])
    · rcases hx with rfl | rfl <;> rcases hy with e | e <;>
        (have h := congrArg Prod.fst e
         linarith [(V.left b).1, (V.left b).2, (V.right a).1, (V.right a).2])
    · exact congrArg Sum.inr (Quot.sound ⟨p, hx, hy⟩)
  let E : Quot (R Θ) ≃ Quot (R Γ) ⊕ Quot (R Δ) :=
    { toFun := Quot.lift (fun e => toParts (V.edge.symm e.1)) fun e e' h => hmeet _ _ (by
        simpa only [Equiv.apply_symm_apply, Subtype.coe_eta] using h)
      invFun := Sum.elim
        (Quot.lift (fun e => inΘ (.inl e.1)) fun e e' ⟨p, h, h'⟩ => Quot.sound ⟨p, by
          simpa only [V.tail_eq, V.head_eq, Sum.elim_inl] using And.intro h h'⟩)
        (Quot.lift (fun e => inΘ (.inr e.1)) fun e e' ⟨p, h, h'⟩ => Quot.sound ⟨p, by
          simpa only [V.tail_eq, V.head_eq, Sum.elim_inr] using And.intro h h'⟩)
      left_inv := by
        rintro ⟨e⟩
        show Sum.elim _ _ (toParts (V.edge.symm e.1)) = Quot.mk _ e
        have h : inΘ (V.edge.symm e.1) = Quot.mk _ e :=
          congrArg (Quot.mk _) (Subtype.ext (V.edge.apply_symm_apply e.1))
        refine Eq.trans ?_ h
        rcases V.edge.symm e.1 with a | a <;> rfl
      right_inv := by
        rintro (x | x) <;> induction x using Quot.ind with
        | _ e =>
          simp only [Sum.elim_inl, Sum.elim_inr, inΘ]
          rw [Equiv.symm_apply_apply]
          rfl }
  have : ∀ Γ : PlaneWeb, Finite (Quot (R Γ)) := fun Γ =>
    Finite.of_surjective _ Quot.mk_surjective
  exact (Nat.card_congr E).trans Nat.card_sum

variable {D D' D'' : DrawnDiagram}

/-- The oriented resolution of diagrams side by side is made of theirs. -/
theorem joint_orientedState (B : Beside D D' D'') :
    B.joint (orientedState D, orientedState D') = orientedState D'' := by
  funext c
  obtain ⟨x, rfl⟩ := B.cross.surjective c
  refine Fin.ext ((B.joint_val _ _ x).trans ?_)
  rcases x with a | a <;> rfl

/-- The root level of diagrams side by side is the sum of theirs. -/
theorem rootLevel_union (B : Beside D D' D'') :
    FloerLinks.LocalMaps.rootLevel D'' = FloerLinks.LocalMaps.rootLevel D + FloerLinks.LocalMaps.rootLevel D' := by
  classical
  have hC := circlesOf_webUnion (B.webUnion (orientedState D) (orientedState D'))
  rw [joint_orientedState] at hC
  unfold FloerLinks.LocalMaps.rootLevel
  rw [hC, Nat.cast_add, B.sum_cross]
  simp only [B.isPositive_iff, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The number of a foam into a web: zero unless it is thin. -/
def foamNumber {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ) : ℤ :=
  open Classical in
  if hF : ∀ f, F.thickness f = 1 then
    MvPolynomial.constantCoeff (F.numerator (singleColouring (N := 1) hF 0)) *
      ((Int.negOnePow ((eulerChar F.vertex Finset.univ + Γ.circlesOf Finset.univ) / 2) : ℤˣ) : ℤ)
  else 0

/-- The Euler characteristic of a thin foam has the parity of its circles. -/
theorem even_eulerChar_add_circles {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (hF : ∀ f, F.thickness f = 1) (hfill : IsFillable (monochrome (Γ := Γ) (0 : Fin 1))) :
    Even (eulerChar F.vertex Finset.univ + Γ.circlesOf Finset.univ) := by
  classical
  have h := F.even_eulerChar_monochrome_add_circlesOf (singleColouring (N := 1) hF 0)
    (show F.topPigments (singleColouring (N := 1) hF 0) = monochrome 0 from funext fun _ => rfl)
    hfill 0
  have h₁ : (singleColouring (N := 1) hF 0).monochrome 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun t => by
      simp [Colouring.monochrome, Colouring.pigments, singleColouring]
  have h₂ : (Finset.univ.filter fun e => (0 : Fin 1) ∈ monochrome (Γ := Γ) (0 : Fin 1) e) =
      Finset.univ := Finset.eq_univ_iff_forall.2 fun e => by simp [monochrome]
  rwa [h₁, h₂] at h

variable (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured)

include hD in
/-- The constant term of the polynomial of the class of a foam. -/
theorem constantTerm_foamClass (r : {r : D.State // D.stateDegree r = 0})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)) [Decidable (r.1 = orientedState D)] :
    constantTerm (chainPoly hD (LinearMap.single (SymPoly 1 ℤ)
      (fun s : {r : D.State // D.stateDegree r = 0} => StateSpace 1 ℤ (D.resolution s.1)) r
      (StateSpace.foamClass 1 ℤ F))) =
      if r.1 = orientedState D then foamNumber F else 0 := by
  classical
  show MvPolynomial.constantCoeff (chainPoly hD _).1 = _
  split_ifs with hr
  swap
  · have h : chainPoly hD (LinearMap.single (SymPoly 1 ℤ)
        (fun s : {r : D.State // D.stateDegree r = 0} => StateSpace 1 ℤ (D.resolution s.1)) r
        (StateSpace.foamClass 1 ℤ F)) = 0 := by
      refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1) ?_)
      show toFraction _ = toFraction (0 : SymPoly 1 ℤ).1
      rw [algebraMap_chainPoly, rootRatio_apply, rootValue_apply, LinearMap.single_apply,
        Pi.single_eq_of_ne fun e => hr (congrArg Subtype.val e).symm, map_zero,
        ZeroMemClass.coe_zero, map_zero]
      simp
    rw [h]
    exact map_zero _
  · obtain ⟨r, hr'⟩ := r
    obtain rfl : r = orientedState D := hr
    have hval : toFraction (chainPoly hD (LinearMap.single (SymPoly 1 ℤ)
        (fun s : {r : D.State // D.stateDegree r = 0} => StateSpace 1 ℤ (D.resolution s.1))
        ⟨orientedState D, hr'⟩ (StateSpace.foamClass 1 ℤ F))).1 =
        colourVector 1 F (monochrome 0) *
          (rootGauge (D.resolution (orientedState D)) (0 : Fin 1))⁻¹ := by
      rw [algebraMap_chainPoly, rootRatio_apply, rootValue_apply, LinearMap.single_apply,
        Pi.single_eq_same, stateVector_foamClass]
    have hfill := isFillable_monochrome (N := 1) hD 0
    unfold foamNumber
    split_ifs with hthin
    · rw [colourVector_monochrome_of_thin F hthin hfill] at hval
      have n0 := rootGauge_ne_zero hfill
      have h : (chainPoly hD (LinearMap.single (SymPoly 1 ℤ)
          (fun s : {r : D.State // D.stateDegree r = 0} => StateSpace 1 ℤ (D.resolution s.1))
          ⟨orientedState D, hr'⟩ (StateSpace.foamClass 1 ℤ F))).1 =
          F.numerator (singleColouring hthin 0) *
            (((Int.negOnePow ((eulerChar F.vertex Finset.univ +
              (D.resolution (orientedState D)).circlesOf Finset.univ) / 2) : ℤˣ) : ℤ) :
                MvPolynomial (Fin 1) ℤ) := by
        refine IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1) ?_
        show toFraction _ = toFraction _
        rw [hval, map_mul, map_intCast, Int.cast_negOnePow]
        field_simp
      rw [h, map_mul, map_intCast]
      rfl
    · rw [colourVector_eq_zero_of_thick F hthin, zero_mul] at hval
      rw [IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1)
        (hval.trans (map_zero toFraction).symm), map_zero]

variable (k : Type) [CommRing k]

include hD in
/-- The number of the chain of a foam. -/
theorem chainValue_foamChain (r : {r : D.State // D.stateDegree r = 0})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)) [Decidable (r.1 = orientedState D)] :
    chainValue k hD (foamChain 1 k r F) =
      ((if r.1 = orientedState D then foamNumber F else 0 : ℤ) : k) := by
  rw [← constantTerm_foamClass hD r F]
  exact (chainValue_tmul k hD 1 _).trans (mul_one _)

/-- **The number of a foam union is the product of the numbers.** -/
theorem foamNumber_union {Γ Δ Θ : PlaneWeb} (V : WebUnion Γ Δ Θ)
    {F : FoamBetween PlaneWeb.empty Γ} {G : FoamBetween PlaneWeb.empty Δ}
    {W : FoamBetween PlaneWeb.empty Θ} (h : IsFoamUnion F G W)
    (hΓ : IsFillable (monochrome (Γ := Γ) (0 : Fin 1)))
    (hΔ : IsFillable (monochrome (Γ := Δ) (0 : Fin 1))) :
    foamNumber W = foamNumber F * foamNumber G := by
  classical
  obtain ⟨U, -, hU⟩ := exists_union_of_isFoamUnion V h
  have hthin : (∀ f, W.thickness f = 1) ↔
      (∀ f, F.thickness f = 1) ∧ ∀ f, G.thickness f = 1 := by
    refine ⟨fun hW => ⟨fun f => (U.thickness_facetL f).trans (hW _),
      fun f => (U.symm.thickness_facetL f).trans (hW _)⟩, fun hFG f => ?_⟩
    obtain ⟨x | x, rfl⟩ := U.facetEquiv.surjective f
    · exact (U.thickness_facetL x).symm.trans (hFG.1 x)
    · exact (U.symm.thickness_facetL x).symm.trans (hFG.2 x)
  unfold foamNumber
  by_cases hW : ∀ f, W.thickness f = 1
  · obtain ⟨hF, hG⟩ := hthin.1 hW
    rw [dif_pos hW, dif_pos hF, dif_pos hG]
    obtain ⟨p, hp⟩ := even_eulerChar_add_circles F hF hΓ
    obtain ⟨q, hq⟩ := even_eulerChar_add_circles G hG hΔ
    have hχ : eulerChar W.vertex Finset.univ =
        eulerChar F.vertex Finset.univ + eulerChar G.vertex Finset.univ := by
      refine (U.eulerChar_eq Finset.univ).trans ?_
      simp
    rw [hU, map_mul, eq_singleColouring hF (U.colL _), eq_singleColouring hG (U.colR _), hχ,
      circlesOf_webUnion V, Nat.cast_add,
      show (eulerChar F.vertex Finset.univ + eulerChar G.vertex Finset.univ +
        ((Γ.circlesOf Finset.univ : ℤ) + Δ.circlesOf Finset.univ)) / 2 =
        (eulerChar F.vertex Finset.univ + Γ.circlesOf Finset.univ) / 2 +
          (eulerChar G.vertex Finset.univ + Δ.circlesOf Finset.univ) / 2 by omega,
      Int.negOnePow_add, Units.val_mul]
    ring
  · rw [dif_neg hW]
    rcases not_and_or.1 (mt hthin.2 hW) with hF | hG
    · rw [dif_neg hF, zero_mul]
    · rw [dif_neg hG, mul_zero]

include hD in
/-- The number of a class is the sum of the numbers of its foams. -/
theorem homValue_sum {i j : ℤ}
    (c : ↥(D.specialPart 1 ℤ k i j ⊓ LinearMap.ker (D.specialDifferential 1 ℤ k i (i + 1))))
    {ι : Type} [Fintype ι] (a : ι → k) (r : ι → {r : D.State // D.stateDegree r = i})
    (F : ∀ u, FoamBetween PlaneWeb.empty (D.resolution (r u).1))
    (hc : c.1 = ∑ u, a u • foamChain 1 k (r u) (F u))
    [DecidableEq D.State] :
    homValue k hD (KhR.of 1 k D i j (Submodule.Quotient.mk c)) =
      ∑ u, a u * ((if (r u).1 = orientedState D then foamNumber (F u) else 0 : ℤ) : k) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [homValue_lof hD j c, hc, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, chainValue_foamChain hD k (r u) (F u), smul_eq_mul]
  · have := subsingleton_specialHomology (k := k) hD (p := (i, j))
      fun h => hi (congrArg Prod.fst h)
    refine (congrArg (fun z => homValue k hD (KhR.of 1 k D i j z))
      (Subsingleton.elim (α := (D.specialHomology 1 ℤ k i j : Type)) _ 0)).trans ?_
    rw [map_zero, map_zero]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [if_neg fun e => hi ((r u).2.symm.trans (by rw [e, stateDegree_orientedState])),
      Int.cast_zero, mul_zero]

include hD hD' hD'' in
/-- **Split products multiply numbers.** -/
theorem homValue_isSplitProduct (hs : IsSideBySide D D' D'') {x : KhR 1 k D} {y : KhR 1 k D'}
    {z : KhR 1 k D''} (h : IsSplitProduct 1 k x y z) :
    homValue k hD'' z = homValue k hD x * homValue k hD' y := by
  classical
  obtain ⟨B⟩ := exists_beside hs hD hD' hD''
  obtain ⟨i, j, i', j', cx, cy, cz, m, n, a, b, r, r', t, F, G, W, hW, hx, hy, hz,
    rfl, rfl, rfl⟩ := h
  rw [homValue_sum hD k cx a r F hx, homValue_sum hD' k cy b r' G hy,
    homValue_sum hD'' k cz (fun p : Fin m × Fin n => a p.1 * b p.2) (fun p => t p.1 p.2)
      (fun p => W p.1 p.2) (hz.trans (Fintype.sum_prod_type'
        fun u v => (a u * b v) • foamChain 1 k (t u v) (W u v)).symm),
    Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have ht : (t u v).1 = orientedState D'' ↔
      (r u).1 = orientedState D ∧ (r' v).1 = orientedState D' := by
    rw [(B.isJointState_iff _ _ _).1 (hW u v).1, ← joint_orientedState B, B.joint.injective.eq_iff,
      Prod.ext_iff]
  by_cases hr : (r u).1 = orientedState D ∧ (r' v).1 = orientedState D'
  · have hV : Nonempty (WebUnion (D.resolution (r u).1) (D'.resolution (r' v).1)
        (D''.resolution (t u v).1)) := by
      rw [(B.isJointState_iff _ _ _).1 (hW u v).1]
      exact ⟨B.webUnion _ _⟩
    have hfill : IsFillable (monochrome (Γ := D.resolution (r u).1) (0 : Fin 1)) := by
      rw [hr.1]
      exact isFillable_monochrome hD 0
    have hfill' : IsFillable (monochrome (Γ := D'.resolution (r' v).1) (0 : Fin 1)) := by
      rw [hr.2]
      exact isFillable_monochrome hD' 0
    rw [if_pos (ht.2 hr), if_pos hr.1, if_pos hr.2,
      foamNumber_union hV.some (hW u v).2 hfill hfill', Int.cast_mul]
    ring
  · rw [if_neg (mt ht.1 hr)]
    rcases not_and_or.1 hr with h' | h' <;> simp [h']

end KhovanovStudies.LasagnaOne

end
