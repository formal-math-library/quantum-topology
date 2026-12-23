/-
Framed points as families, and isotopies between them.
-/
import Canon.FurtherTheorems.NormalTangle
import Mathlib.Analysis.Convex.PathConnected

/-!
# Isotopies of framed points

A framed `0`-tangle is described by a family of points with bases, and isotopies by families of
paths.  Isotopy is an equivalence relation, and juxtaposition and mirror images respect it.

## Main definitions

* `FurtherTheorems.FramedPoints.IsFamily`: a family describes a framed `0`-tangle.

## Main results

* `FurtherTheorems.FramedPoints.IsFamily.isIsotopic`: isotopies from families of paths.
* `FurtherTheorems.FramedPoints.IsFamily.isIsotopic_slide`: points may slide along a coordinate axis
  as long as no two of them meet.
-/

open Set

namespace FurtherTheorems.FramedPoints

variable {k : ℕ} {ι κ : Type*} {S T U : FramedPoints k}

/-- The framed `0`-tangle `S` consists of the points `p a` with the bases `f a`. -/
def IsFamily (S : FramedPoints k) (p : ι → EuclideanSpace ℝ (Fin (k + 1)))
    (f : ι → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) : Prop :=
  ∃ e : ι ≃ S.carrier, (∀ a, (e a : EuclideanSpace ℝ (Fin (k + 1))) = p a) ∧
    ∀ a, S.framing.frame (e a) = f a

theorem isFamily_self (S : FramedPoints k) :
    S.IsFamily (Subtype.val : S.carrier → _) S.framing.frame :=
  ⟨.refl _, fun _ => rfl, fun _ => rfl⟩

variable {p : ι → EuclideanSpace ℝ (Fin (k + 1))}
  {f : ι → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))}
  {q : κ → EuclideanSpace ℝ (Fin (k + 1))} {g : κ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))}

theorem isFamily_ofFamily [Finite ι] (hinj : Function.Injective p)
    (hp : ∀ a i, p a i ∈ Ioo (0 : ℝ) 1) (hf : ∀ a, LinearIndependent ℝ (f a)) :
    (ofFamily p f hp hf).IsFamily p f :=
  ⟨.ofInjective p hinj, fun _ => rfl,
    fun a => congrArg f (hinj (Exists.choose_spec (p := fun b => p b = p a) _))⟩

variable (k) in
theorem isFamily_empty : (empty k).IsFamily (ι := Empty) nofun nofun :=
  isFamily_ofFamily nofun _ _

variable (k) in
theorem isFamily_point : (point k).IsFamily (fun _ : Unit => WithLp.toLp 2 fun _ => 1 / 2)
    fun _ => EuclideanSpace.basisFun (Fin (k + 1)) ℝ :=
  isFamily_ofFamily (Function.injective_of_subsingleton _) _ _

namespace IsFamily

theorem comp_equiv (h : S.IsFamily p f) (d : κ ≃ ι) : S.IsFamily (p ∘ d) (f ∘ d) := by
  obtain ⟨e, he, hf⟩ := h
  exact ⟨d.trans e, fun a => he _, fun a => hf _⟩

theorem injective (h : S.IsFamily p f) : Function.Injective p := by
  obtain ⟨e, he, -⟩ := h
  exact fun a b hab => e.injective (Subtype.ext (by rw [he, he, hab]))

theorem mem_Ioo (h : S.IsFamily p f) (a : ι) (i : Fin (k + 1)) : p a i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨e, he, -⟩ := h
  exact he a ▸ S.mem_Ioo _ (e a).2 i

theorem linearIndependent (h : S.IsFamily p f) (a : ι) : LinearIndependent ℝ (f a) := by
  obtain ⟨e, -, hf⟩ := h
  exact hf a ▸ S.framing.linearIndependent_frame _

theorem beside (hS : S.IsFamily p f) (i : Fin (k + 1)) (hT : T.IsFamily q g) :
    (S.beside i T).IsFamily
      (Sum.elim (fun a => mapCoord i (· / 2) (p a)) fun b =>
        mapCoord i (fun t => (t + 1) / 2) (q b))
      (Sum.elim f g) := by
  obtain ⟨e, he, hf⟩ := hS
  obtain ⟨d, hd, hg⟩ := hT
  have h : (S.beside i T).IsFamily _ _ := isFamily_ofFamily ?_ _ _
  · convert h.comp_equiv (e.sumCongr d) using 1
    · funext a
      cases a <;> simp [he, hd]
    · funext a
      cases a <;> simp [hf, hg]
  · refine ((mapCoord_injective fun a b h => ?_).comp Subtype.val_injective).sumElim
      ((mapCoord_injective fun a b h => ?_).comp Subtype.val_injective) fun a b h => ?_
    · exact (div_left_inj' two_ne_zero).1 h
    · exact add_right_cancel ((div_left_inj' two_ne_zero).1 h)
    · have h' := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 1)) => x i) h
      simp only [Function.comp_apply, mapCoord_self] at h'
      linarith [(S.mem_Ioo a a.2 i).2, (T.mem_Ioo b b.2 i).1]

theorem mirror (hS : S.IsFamily p f) (i : Fin (k + 1)) :
    (S.mirror i).IsFamily (fun a => mapCoord i (1 - ·) (p a))
      fun a j => coordReflection i (f a j) := by
  obtain ⟨e, he, hf⟩ := hS
  have h : (S.mirror i).IsFamily _ _ := isFamily_ofFamily
    ((mapCoord_injective sub_right_injective).comp Subtype.val_injective) _ _
  convert h.comp_equiv e using 1
  · funext a
    simp [he]
  · funext a
    simp [hf]

/-- A continuous family of framed `0`-tangles is an isotopy. -/
theorem isIsotopic {P : ι → unitInterval → EuclideanSpace ℝ (Fin (k + 1))}
    {F : ι → unitInterval → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))}
    (hS : S.IsFamily (fun a => P a 0) fun a => F a 0)
    (hT : T.IsFamily (fun a => P a 1) fun a => F a 1) (hP : ∀ a, Continuous (P a))
    (hF : ∀ a, Continuous (F a))
    (h : ∀ t, ∃ U : FramedPoints k, U.IsFamily (fun a => P a t) fun a => F a t) :
    S.IsIsotopic T := by
  obtain ⟨e, he, hf⟩ := hS
  obtain ⟨d, hd, hg⟩ := hT
  choose U hU using h
  exact ⟨{
    equiv := e.symm.trans d
    path := fun x => ⟨⟨P (e.symm x), hP _⟩, by simp [← he], (hd _).symm⟩
    framePath := fun x => ⟨⟨F (e.symm x), hF _⟩, by simp [← hf], (hg _).symm⟩
    injective_path := fun t => (hU t).injective.comp e.symm.injective
    path_mem_Ioo := fun x t => (hU t).mem_Ioo _
    linearIndependent_framePath := fun x t => (hU t).linearIndependent _ }⟩

/-- Two framed `0`-tangles that are described by the same family are isotopic. -/
theorem isIsotopic_of_eq {r : ι → EuclideanSpace ℝ (Fin (k + 1))}
    {h : ι → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))} (hS : S.IsFamily p f)
    (hT : T.IsFamily r h) (hpr : ∀ a, p a = r a) (hfh : ∀ a, f a = h a) : S.IsIsotopic T := by
  obtain rfl : p = r := funext hpr
  obtain rfl : f = h := funext hfh
  exact IsFamily.isIsotopic (P := fun a _ => p a) (F := fun a _ => f a) hS hT
    (fun _ => continuous_const) (fun _ => continuous_const) fun _ => ⟨S, hS⟩

/-- The points of a framed `0`-tangle may slide along a coordinate axis as long as no two of them
meet: those on a parallel to this axis keep their order. -/
theorem isIsotopic_slide [Finite ι] {r : ι → EuclideanSpace ℝ (Fin (k + 1))}
    {g : ι → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))} (hS : S.IsFamily p f)
    (hT : T.IsFamily r g) (hfg : ∀ a, f a = g a) (i : Fin (k + 1))
    (hr : ∀ a, ∀ j ≠ i, r a j = p a j)
    (h : ∀ a b, (∀ j ≠ i, p a j = p b j) → p a i < p b i → r a i < r b i) : S.IsIsotopic T := by
  obtain rfl : f = g := funext hfg
  have hlt : ∀ (t : unitInterval) a b, (∀ j ≠ i, p a j = p b j) → p a i < p b i →
      (1 - (t : ℝ)) * p a i + t * r a i < (1 - (t : ℝ)) * p b i + t * r b i := by
    intro t a b hab hlt
    have h1 := h a b hab hlt
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · simpa [← h0] using hlt
    · nlinarith [t.2.2]
  refine IsFamily.isIsotopic (P := fun a t => (1 - (t : ℝ)) • p a + (t : ℝ) • r a)
    (F := fun a _ => f a) (by simpa using hS) (by simpa using hT) (fun a => by fun_prop)
    (fun _ => continuous_const) fun t => ⟨_, isFamily_ofFamily (fun a b hab => ?_) (fun a j => ?_)
      hS.linearIndependent⟩
  · have hj : ∀ j, (1 - (t : ℝ)) * p a j + t * r a j = (1 - (t : ℝ)) * p b j + t * r b j :=
      fun j => congrArg (fun x : EuclideanSpace ℝ (Fin (k + 1)) => x j) hab
    have hne : ∀ j ≠ i, p a j = p b j := fun j hji => by
      have := hj j
      rw [hr a j hji, hr b j hji] at this
      linarith
    refine hS.injective (PiLp.ext fun j => ?_)
    rcases eq_or_ne j i with rfl | hji
    · rcases lt_trichotomy (p a j) (p b j) with h' | h' | h'
      · exact absurd (hj j) (hlt t a b hne h').ne
      · exact h'
      · exact absurd (hj j) (hlt t b a (fun j hj => (hne j hj).symm) h').ne'
    · exact hne j hji
  · exact (convex_Ioo (0 : ℝ) 1) (hS.mem_Ioo a j) (hT.mem_Ioo a j) (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel _ _)

end IsFamily

theorem Isotopy.isFamily_zero (H : S.Isotopy T) :
    S.IsFamily (fun x => H.path x 0) fun x => H.framePath x 0 :=
  ⟨.refl _, fun x => (H.path x).source.symm, fun x => (H.framePath x).source.symm⟩

theorem Isotopy.isFamily_one (H : S.Isotopy T) :
    T.IsFamily (fun x => H.path x 1) fun x => H.framePath x 1 :=
  ⟨H.equiv, fun x => (H.path x).target.symm, fun x => (H.framePath x).target.symm⟩

/-- At every time an isotopy is a framed `0`-tangle. -/
theorem Isotopy.exists_isFamily (H : S.Isotopy T) (t : unitInterval) :
    ∃ U : FramedPoints k, U.IsFamily (fun x => H.path x t) fun x => H.framePath x t :=
  ⟨_, isFamily_ofFamily (H.injective_path t) (fun x => H.path_mem_Ioo x t)
    fun x => H.linearIndependent_framePath x t⟩

namespace IsIsotopic

theorem refl (S : FramedPoints k) : S.IsIsotopic S :=
  (isFamily_self S).isIsotopic_of_eq (isFamily_self S) (fun _ => rfl) fun _ => rfl

theorem symm : S.IsIsotopic T → T.IsIsotopic S := by
  rintro ⟨H⟩
  exact IsFamily.isIsotopic (P := fun x => (H.path x).symm) (F := fun x => (H.framePath x).symm)
    (by simpa using H.isFamily_one) (by simpa using H.isFamily_zero)
    (fun x => (H.path x).symm.continuous) (fun x => (H.framePath x).symm.continuous)
    fun t => H.exists_isFamily _

theorem trans : S.IsIsotopic T → T.IsIsotopic U → S.IsIsotopic U := by
  rintro ⟨H⟩ ⟨K⟩
  refine IsFamily.isIsotopic (P := fun x => (H.path x).trans (K.path (H.equiv x)))
    (F := fun x => (H.framePath x).trans (K.framePath (H.equiv x)))
    (by simpa using isFamily_self S)
    (by simpa [Function.comp_def] using (isFamily_self U).comp_equiv (H.equiv.trans K.equiv))
    (fun x => ((H.path x).trans _).continuous) (fun x => ((H.framePath x).trans _).continuous)
    fun t => ?_
  simp only [Path.trans_apply]
  split_ifs
  · exact H.exists_isFamily _
  · exact (K.exists_isFamily _).imp fun V hV => hV.comp_equiv H.equiv

theorem beside {S' T' : FramedPoints k} (i : Fin (k + 1)) :
    S.IsIsotopic S' → T.IsIsotopic T' → (S.beside i T).IsIsotopic (S'.beside i T') := by
  rintro ⟨H⟩ ⟨K⟩
  refine IsFamily.isIsotopic
    (P := fun a t => Sum.elim (fun x => mapCoord i (· / 2) (H.path x t))
      (fun x => mapCoord i (fun t => (t + 1) / 2) (K.path x t)) a)
    (F := fun a t => Sum.elim (fun x => H.framePath x t) (fun x => K.framePath x t) a)
    (H.isFamily_zero.beside i K.isFamily_zero) (H.isFamily_one.beside i K.isFamily_one)
    (Sum.rec (fun x => (continuous_mapCoord (by fun_prop)).comp (H.path x).continuous)
      fun x => (continuous_mapCoord (by fun_prop)).comp (K.path x).continuous)
    (Sum.rec (fun x => (H.framePath x).continuous) fun x => (K.framePath x).continuous) fun t => ?_
  obtain ⟨U, hU⟩ := H.exists_isFamily t
  obtain ⟨V, hV⟩ := K.exists_isFamily t
  exact ⟨_, hU.beside i hV⟩

theorem mirror (i : Fin (k + 1)) : S.IsIsotopic T → (S.mirror i).IsIsotopic (T.mirror i) := by
  rintro ⟨H⟩
  exact IsFamily.isIsotopic (P := fun x t => mapCoord i (1 - ·) (H.path x t))
    (F := fun x t j => coordReflection i (H.framePath x t j)) (H.isFamily_zero.mirror i)
    (H.isFamily_one.mirror i)
    (fun x => (continuous_mapCoord (by fun_prop)).comp (H.path x).continuous)
    (fun x => continuous_pi fun j => (coordReflection i).continuous.comp
      ((continuous_apply j).comp (H.framePath x).continuous))
    fun t => let ⟨_, hU⟩ := H.exists_isFamily t; ⟨_, hU.mirror i⟩

end IsIsotopic

end FurtherTheorems.FramedPoints
