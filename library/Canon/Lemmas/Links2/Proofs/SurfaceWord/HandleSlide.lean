/-
The slide and the exchange of handles of a closed surface, and the official mapping classes.
-/
import Canon.Lemmas.Links2.SurfaceWord.Twists
import Canon.Lemmas.Surface.SurfaceGroupInvolved.HandleSlide

/-!
# The slide and the exchange of handles of a closed surface

The proofs on the finite quotients of mapping class groups use two automorphisms of the group of a
closed surface of genus at least three.  Both come from mapping classes of the surface with one
boundary circle.

## Main results

* `Published2.Links.SurfaceWord.exchange_eq`: the exchange is the official one.
* `Published2.Links.SurfaceWord.slide_eq`: the slide is a product of two official Dehn twists, up
  to an inner automorphism.
* `Published2.Links.SurfaceWord.slideHom_eq`: the slide as an endomorphism is the same map.
-/

open Surface.surfaceGroup Published2.SurfaceWord

namespace Published2.Links.SurfaceWord

variable {m : ℕ}

/-- **The exchange** of the handles `1` and `2` in the proofs is the official one, for every genus
at least three. -/
theorem exchange_eq :
    Surface.surfaceGroup.exchange = toClosed (m + 3) (Published2.SurfaceWord.exchange 1) := by
  have h1 : (1 : Fin (m + 2)).castSucc = 1 := rfl
  have h2 : (1 : Fin (m + 2)).succ = 2 := rfl
  have h02 : (0 : Fin (m + 3)) ≠ 2 := (Fin.succ_ne_zero (1 : Fin (m + 2))).symm
  have h21 : (2 : Fin (m + 3)) ≠ 1 :=
    (Fin.succ_injective _).ne (Fin.succ_ne_zero (0 : Fin (m + 1)))
  have h3 (i : Fin m) : i.succ.succ.succ ≠ 1 ∧ i.succ.succ.succ ≠ 2 :=
    ⟨(Fin.succ_injective _).ne (Fin.succ_ne_zero _),
      (Fin.succ_injective _).ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))⟩
  have hA (i : Fin (m + 3)) : PresentedGroup.mk {Surface.surfaceRelator (m + 3)} (a i) = genA i :=
    rfl
  have hB (i : Fin (m + 3)) : PresentedGroup.mk {Surface.surfaceRelator (m + 3)} (b i) = genB i :=
    rfl
  refine MulEquiv.toMonoidHom_injective (hom_ext (fun i => ?_) fun i => ?_)
  · refine .trans ?_ (congrArg (PresentedGroup.mk _) (exchange_a 1 i)).symm
    revert i
    simp [Fin.forall_fin_succ, Surface.surfaceGroup.exchange, exchangeHom,
      hA, hB, h1, h2, h3, h02, h21, commutatorElement_def, mul_assoc]
  · refine .trans ?_ (congrArg (PresentedGroup.mk _) (exchange_b 1 i)).symm
    revert i
    simp [Fin.forall_fin_succ, Surface.surfaceGroup.exchange, exchangeHom,
      hA, hB, h1, h2, h3, h02, h21, commutatorElement_def, mul_assoc]

/-- A mapping class that carries the curve that joins the handles `0` and `1` to the curve
`a 0 * (b 1)⁻¹`. -/
def slideMap : stabilizer (m + 3) :=
  ofImages
    (fun k => if k = 0 then rim k * (a k)⁻¹ else if k = 1 then (b k)⁻¹ else a k)
    (fun k => if k = 0 then (a k)⁻¹ * (b k)⁻¹ * (a k)⁻¹ else if k = 1 then b k * a k else b k)
    (fun k => if k = 0 then b k * (a k)⁻¹ * (b k)⁻¹ else if k = 1 then a k * b k else a k)
    (fun k => if k = 0 then b k * a k * (b k)⁻¹ * a k * (b k)⁻¹ else
      if k = 1 then (a k)⁻¹ else b k)
    (fun k => by
      by_cases h : k = 0 <;> by_cases h' : k = 1 <;> simp [h, h', commutatorElement_def, mul_assoc])
    (fun k => by
      by_cases h : k = 0 <;> by_cases h' : k = 1 <;> simp [h, h', commutatorElement_def, mul_assoc])
    (congrArg (fun f => (List.ofFn f).prod) (funext fun k => by
      by_cases h : k = 0 <;> by_cases h' : k = 1 <;>
        simp [h, h', commutatorElement_def, mul_assoc]))

private theorem slideMap_a (k : Fin (m + 3)) : slideMap.1 (a k) =
    if k = 0 then rim k * (a k)⁻¹ else if k = 1 then (b k)⁻¹ else a k :=
  FreeGroup.lift_apply_of ..

private theorem slideMap_b (k : Fin (m + 3)) : slideMap.1 (b k) =
    if k = 0 then (a k)⁻¹ * (b k)⁻¹ * (a k)⁻¹ else if k = 1 then b k * a k else b k :=
  FreeGroup.lift_apply_of ..

private theorem slideMap_symm_a (k : Fin (m + 3)) : slideMap.1.symm (a k) =
    if k = 0 then b k * (a k)⁻¹ * (b k)⁻¹ else if k = 1 then a k * b k else a k :=
  FreeGroup.lift_apply_of ..

private theorem slideMap_symm_b (k : Fin (m + 3)) : slideMap.1.symm (b k) =
    if k = 0 then b k * a k * (b k)⁻¹ * a k * (b k)⁻¹ else if k = 1 then (a k)⁻¹ else b k :=
  FreeGroup.lift_apply_of ..

/-- The curve that joins the handles `0` and `1` goes to the curve `a 0 * (b 1)⁻¹`. -/
theorem slideMap_joiningCurve :
    slideMap.1 (joiningCurve 0 1) = a 0 * (b (1 : Fin (m + 3)))⁻¹ := by
  simp [joiningCurve, slideMap_a, slideMap_b, commutatorElement_def, mul_assoc]

/-- **The slide** of the handle `0` along the handle `1` in the proofs is a product of two official
Dehn twists, up to an inner automorphism, for every genus at least three: the twist about the curve
`b 1`, and then the inverse of the twist about the curve `a 0 * (b 1)⁻¹`, which is the image of a
joining curve by `slideMap_joiningCurve`. -/
theorem slide_eq : Surface.surfaceGroup.slide (m := m) =
    MulAut.conj (PresentedGroup.mk _ (a 0 * (b 1)⁻¹)) * toClosed (m + 3)
      ((slideMap * twistC (i := 0) (Nat.le_add_left 2 (m + 1)) * slideMap⁻¹)⁻¹ * twist 1) := by
  have h : 0 + 2 ≤ m + 3 := Nat.le_add_left 2 (m + 1)
  have h1 : (twistC h).1 (a 0) = a 0 := twistC_fst_a (i := 0) h
  have h2 : (twistC h).1 (b 0) = joiningCurve 0 1 * b 0 := twistC_fst_b (i := 0) h rfl
  have h3 : (twistC h).1 (a 1) = joiningCurve 0 1 * a 1 * (joiningCurve 0 1)⁻¹ :=
    twistC_snd_a (i := 0) h rfl
  have h4 : (twistC h).1 (b 1) = b 1 * (joiningCurve 0 1)⁻¹ := twistC_snd_b (i := 0) h rfl
  have h0 (i : Fin (m + 1)) : i.succ.succ ≠ 1 := (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
  have h5 (i : Fin (m + 1)) : (twistC h).1 (a i.succ.succ) = a i.succ.succ ∧
      (twistC h).1 (b i.succ.succ) = b i.succ.succ :=
    twistC_of_ne (i := 0) (j := 1) h rfl (Fin.succ_ne_zero _) (h0 i)
  let s : FreeGroup (Fin (m + 3) ⊕ Fin (m + 3)) := a 0 * (b 1)⁻¹
  have key {x y : FreeGroup (Fin (m + 3) ⊕ Fin (m + 3))}
      (hxy : slideMap.1 ((twistC h).1 (slideMap.1.symm (s⁻¹ * y * s))) = (twist 1).1 x) :
      PresentedGroup.mk {Surface.surfaceRelator (m + 3)} y = PresentedGroup.mk _
        (s * ((slideMap * twistC h * slideMap⁻¹)⁻¹ * twist 1).1 x * s⁻¹) := by
    have h : ((slideMap * twistC h * slideMap⁻¹)⁻¹ * twist 1).1 x = s⁻¹ * y * s :=
      (MulEquiv.symm_apply_eq (slideMap * twistC h * slideMap⁻¹).1).2 hxy.symm
    rw [h]
    congr 1
    group
  have hs (x) : Surface.surfaceGroup.slide.toMonoidHom x = slideHom (m := m) x := rfl
  refine MulEquiv.toMonoidHom_injective (hom_ext ?_ ?_) <;>
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
  · refine ⟨.trans ?_ (key (y := a 0) ?_), .trans ?_ (key (y := (b 1)⁻¹ * a 0 * a 1 * b 1) ?_),
      fun i => .trans ?_ (key (y := s * a i.succ.succ * s⁻¹) ?_)⟩
    · rw [hs, slideHom, ofHandles_genA]
      rfl
    · simp [s, slideMap_symm_a, slideMap_symm_b, slideMap_a, slideMap_b, h1, h2, h3, twist_a,
        slideMap_joiningCurve, commutatorElement_def, mul_assoc]
    · rw [hs, slideHom, ofHandles_genA]
      rfl
    · simp [s, slideMap_symm_a, slideMap_symm_b, slideMap_a, slideMap_b, h1, h2, h3, h4, twist_a,
        slideMap_joiningCurve, commutatorElement_def, mul_assoc]
    · rw [hs, slideHom, ofHandles_genA]
      rfl
    · simp [slideMap_symm_a, slideMap_a, h5, h0, twist_a, mul_assoc]
  · refine ⟨.trans ?_ (key (y := (b 1)⁻¹ * a 0 * b 0) ?_), .trans ?_ (key (y := b 1) ?_),
      fun i => .trans ?_ (key (y := s * b i.succ.succ * s⁻¹) ?_)⟩
    · rw [hs, slideHom, ofHandles_genB]
      rfl
    · simp [s, slideMap_symm_a, slideMap_symm_b, slideMap_a, slideMap_b, h1, h2, h3, twist_b,
        slideMap_joiningCurve, commutatorElement_def, mul_assoc]
    · rw [hs, slideHom, ofHandles_genB]
      rfl
    · simp [s, slideMap_symm_a, slideMap_symm_b, slideMap_a, slideMap_b, h1, h2, h3, twist_b,
        slideMap_joiningCurve, commutatorElement_def, mul_assoc]
    · rw [hs, slideHom, ofHandles_genB]
      rfl
    · simp [slideMap_symm_b, slideMap_b, h5, h0, twist_b, mul_assoc]

/-- The slide as an endomorphism, in the proofs, is the same map. -/
theorem slideHom_eq : slideHom = (Surface.surfaceGroup.slide (m := m)).toMonoidHom :=
  rfl

end Published2.Links.SurfaceWord
