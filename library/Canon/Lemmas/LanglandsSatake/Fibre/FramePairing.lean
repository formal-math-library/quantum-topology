import Canon.Lemmas.ClassicalLanglands.ChernClass.Product
import Canon.Lemmas.LanglandsSatake.Pinning.CocyclePullback

/-!
# Pairings of line bundles from frames

Let three line bundles have frames on the members of a covering.  If, wherever two members meet,
the change of frame of the third is the product of those of the first two, then some pairing of
the first two with values in the third takes frames to frames, so the class of the third is the
sum of their classes.

## Main results

* `LanglandsSatake.exists_isFramePairing_of_frames`: the pairing.
* `LanglandsSatake.chernClass_eq_add_of_frames`: the classes add.
* `LanglandsSatake.chernClass_eq_of_frames`: the same transitions give one class.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands

namespace LanglandsSatake

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {L L' L'' : X.left.Modules}

/-- Sections with one restriction to each member of a covering are equal. -/
theorem eq_of_map_eq {M : X.left.Modules} {ι : Type*} {V : X.left.Opens} (T : ι → X.left.Opens)
    (hT : ∀ i, T i ≤ V) (hcov : V ≤ iSup T) {s t : Γ(M, V)}
    (h : ∀ i, M.presheaf.map (homOfLE (hT i)).op s = M.presheaf.map (homOfLE (hT i)).op t) :
    s = t :=
  let sh : TopCat.Sheaf Ab X.left := ⟨M.presheaf, M.isSheaf⟩
  sh.eq_of_locally_eq' T V (fun i => homOfLE (hT i)) hcov s t h

variable {κ : Type u} (U : κ → X.left.Opens) (e : ∀ a, Γ(L, U a)) (e' : ∀ a, Γ(L', U a))
  (e'' : ∀ a, Γ(L'', U a))

/-- A section `z` is the product of `s` and `t` when its coordinate in each frame of the covering
is the product of theirs. -/
def IsFrameProduct {V : X.left.Opens} (s : Γ(L, V)) (t : Γ(L', V)) (z : Γ(L'', V)) : Prop :=
  ∀ (a : κ) (T : X.left.Opens) (hV : T ≤ V) (ha : T ≤ U a) (r q : Γ(X.left, T)),
    L.presheaf.map (homOfLE hV).op s = r • L.presheaf.map (homOfLE ha).op (e a) →
    L'.presheaf.map (homOfLE hV).op t = q • L'.presheaf.map (homOfLE ha).op (e' a) →
    L''.presheaf.map (homOfLE hV).op z = (r * q) • L''.presheaf.map (homOfLE ha).op (e'' a)

/-- The changes of the frames multiply. -/
def HasProductTransitions : Prop :=
  ∀ (a b : κ) (T : X.left.Opens) (ha : T ≤ U a) (hb : T ≤ U b), IsAffineOpen T →
    ∀ u v : Γ(X.left, T),
      L.presheaf.map (homOfLE hb).op (e b) = u • L.presheaf.map (homOfLE ha).op (e a) →
      L'.presheaf.map (homOfLE hb).op (e' b) = v • L'.presheaf.map (homOfLE ha).op (e' a) →
      L''.presheaf.map (homOfLE hb).op (e'' b) =
        (u * v) • L''.presheaf.map (homOfLE ha).op (e'' a)

variable {U e e' e''} (hU : iSup U = ⊤) (he : ∀ a, IsFrame L (e a))
  (he' : ∀ a, IsFrame L' (e' a))
  (hcompat : HasProductTransitions U e e' e'')

include he he' hcompat in
/-- With such changes of frame the products in two frames agree where both are defined. -/
theorem HasProductTransitions.eq_product {W : X.left.Opens} {a b : κ} (ha : W ≤ U a)
    (hb : W ≤ U b)
    {r r' q q' : Γ(X.left, W)}
    (hr : r • L.presheaf.map (homOfLE ha).op (e a) = r' • L.presheaf.map (homOfLE hb).op (e b))
    (hq : q • L'.presheaf.map (homOfLE ha).op (e' a) =
      q' • L'.presheaf.map (homOfLE hb).op (e' b)) :
    (r * q) • L''.presheaf.map (homOfLE ha).op (e'' a) =
      (r' * q') • L''.presheaf.map (homOfLE hb).op (e'' b) := by
  refine eq_of_map_eq (fun T : {T : X.left.affineOpens // T.1 ≤ W} => T.1.1) (fun T => T.2)
    (fun z hz => ?_) fun T => ?_
  · obtain ⟨T, hT, hzT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hz
    exact Opens.mem_iSup.2 ⟨⟨⟨T, hT⟩, hle⟩, hzT⟩
  · have hra := congrArg (L.presheaf.map (homOfLE T.2).op) hr
    have hqa := congrArg (L'.presheaf.map (homOfLE T.2).op) hq
    obtain ⟨u, hu⟩ := ((he a).map (T.2.trans ha)).exists_unit ((he b).map (T.2.trans hb))
    obtain ⟨v, hv⟩ := ((he' a).map (T.2.trans ha)).exists_unit ((he' b).map (T.2.trans hb))
    have hc := hcompat a b T.1.1 (T.2.trans ha) (T.2.trans hb) T.1.2 u v hu hv
    simp only [Scheme.Modules.map_smul, map_map_sections, hu, hv, ← mul_smul] at hra hqa ⊢
    have h1 := ((he a) T.1.1 (T.2.trans ha)).1 hra
    have h2 := ((he' a) T.1.1 (T.2.trans ha)).1 hqa
    rw [hc, ← mul_smul, map_mul, map_mul, h1, h2]
    congr 1
    ring

include hU he he' hcompat in
/-- **Every pair of sections has exactly one product.** -/
theorem existsUnique_isFrameProduct {V : X.left.Opens} (s : Γ(L, V)) (t : Γ(L', V)) :
    ∃! z, IsFrameProduct U e e' e'' s t z := by
  let sh : TopCat.Sheaf Ab X.left := ⟨L''.presheaf, L''.isSheaf⟩
  have hcov : V ≤ ⨆ a, V ⊓ U a := by rw [← inf_iSup_eq, hU, inf_top_eq]
  choose r hr using fun a => ((he a) (V ⊓ U a) inf_le_right).2
    (L.presheaf.map (homOfLE (inf_le_left : V ⊓ U a ≤ V)).op s)
  choose q hq using fun a => ((he' a) (V ⊓ U a) inf_le_right).2
    (L'.presheaf.map (homOfLE (inf_le_left : V ⊓ U a ≤ V)).op t)
  have hagree : ∀ (a b : κ) (W : X.left.Opens) (hWa : W ≤ V ⊓ U a) (hWb : W ≤ V ⊓ U b),
      L''.presheaf.map (homOfLE hWa).op
          ((r a * q a) • L''.presheaf.map (homOfLE inf_le_right).op (e'' a)) =
        L''.presheaf.map (homOfLE hWb).op
          ((r b * q b) • L''.presheaf.map (homOfLE inf_le_right).op (e'' b)) := by
    intro a b W hWa hWb
    simp only [Scheme.Modules.map_smul, map_map_sections, map_mul]
    have hra := congrArg (L.presheaf.map (homOfLE hWa).op) (hr a)
    have hrb := congrArg (L.presheaf.map (homOfLE hWb).op) (hr b)
    have hqa := congrArg (L'.presheaf.map (homOfLE hWa).op) (hq a)
    have hqb := congrArg (L'.presheaf.map (homOfLE hWb).op) (hq b)
    simp only [Scheme.Modules.map_smul, map_map_sections] at hra hrb hqa hqb
    exact hcompat.eq_product he he' (hWa.trans inf_le_right) (hWb.trans inf_le_right)
      (hra.trans hrb.symm) (hqa.trans hqb.symm)
  obtain ⟨z, hz, huniq⟩ := sh.existsUnique_gluing' (fun a => V ⊓ U a) V
    (fun a => homOfLE inf_le_left) hcov
    (fun a => (r a * q a) • L''.presheaf.map (homOfLE inf_le_right).op (e'' a))
    (fun a b => hagree a b _ inf_le_left inf_le_right)
  have hz' : ∀ a, L''.presheaf.map (homOfLE (inf_le_left : V ⊓ U a ≤ V)).op z =
      (r a * q a) • L''.presheaf.map (homOfLE inf_le_right).op (e'' a) := hz
  refine ⟨z, fun a T hV ha r' q' hr' hq' => ?_, fun w hw => huniq w fun a =>
    hw a _ inf_le_left inf_le_right _ _ (hr a).symm (hq a).symm⟩
  have hTa : T ≤ V ⊓ U a := le_inf hV ha
  have h1 := congrArg (L''.presheaf.map (homOfLE hTa).op) (hz' a)
  have hra := congrArg (L.presheaf.map (homOfLE hTa).op) (hr a)
  have hqa := congrArg (L'.presheaf.map (homOfLE hTa).op) (hq a)
  simp only [Scheme.Modules.map_smul, map_map_sections, map_mul] at h1 hra hqa
  rw [h1, (he a T ha).1 (hra.trans hr'), (he' a T ha).1 (hqa.trans hq')]

variable (he'' : ∀ a, IsFrame L'' (e'' a))

include hU he he' he'' hcompat in
/-- **The pairing of frames.** -/
theorem exists_isFramePairing_of_frames :
    ∃ β : ∀ V : X.left.Opens, Γ(L, V) → Γ(L', V) → Γ(L'', V), IsFramePairing β := by
  choose β hβ huniq using fun (V : X.left.Opens) (s : Γ(L, V)) (t : Γ(L', V)) =>
    existsUnique_isFrameProduct hU he he' hcompat s t
  refine ⟨β, ⟨fun {V W} h s t => huniq W _ _ _ fun a T hW ha r q hr hq => ?_,
    fun {V} r q s t => (huniq V _ _ _ fun a T hV ha r' q' hr hq => ?_).symm,
    fun {V} s t hs ht => ?_⟩⟩
  · rw [map_map_sections] at hr hq ⊢
    exact hβ V s t a T (hW.trans h) ha r q hr hq
  · obtain ⟨r₀, hr₀⟩ := (he a T ha).2 (L.presheaf.map (homOfLE hV).op s)
    obtain ⟨q₀, hq₀⟩ := (he' a T ha).2 (L'.presheaf.map (homOfLE hV).op t)
    have h0 := hβ V s t a T hV ha r₀ q₀ hr₀.symm hq₀.symm
    simp only [Scheme.Modules.map_smul, ← hr₀, ← hq₀, ← mul_smul] at hr hq
    rw [Scheme.Modules.map_smul, h0, ← mul_smul, map_mul, ← (he a T ha).1 hr,
      ← (he' a T ha).1 hq]
    congr 1
    ring
  · refine isFrame_of_iSup_eq (fun a => V ⊓ U a) (fun a => inf_le_left)
      (by rw [← inf_iSup_eq, hU, inf_top_eq]) fun a => ?_
    obtain ⟨u, hu⟩ := ((he a).map (inf_le_right : V ⊓ U a ≤ U a)).exists_unit
      (hs.map (inf_le_left : V ⊓ U a ≤ V))
    obtain ⟨v, hv⟩ := ((he' a).map (inf_le_right : V ⊓ U a ≤ U a)).exists_unit
      (ht.map (inf_le_left : V ⊓ U a ≤ V))
    rw [hβ V s t a _ inf_le_left inf_le_right u v hu hv, ← Units.val_mul]
    exact isFrame_units_smul (u * v) ((he'' a).map _)

include hU he he' he'' hcompat in
/-- **The classes add.** -/
theorem chernClass_eq_add_of_frames [CharZero k] (hL : HasFrames L) (hL' : HasFrames L')
    (hL'' : HasFrames L'') :
    chernClass X L'' hL'' = chernClass X L hL + chernClass X L' hL' := by
  obtain ⟨β, hβ⟩ := exists_isFramePairing_of_frames hU he he' hcompat he''
  exact chernClass_eq_add hβ hL hL' hL''

section SameTransitions

/-- Line bundles with frames of the same transitions have the same class. -/
theorem chernClass_eq_of_frames [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    {L L' : X.left.Modules} {κ : Type u} {U : κ → X.left.Opens} (hU : iSup U = ⊤)
    {e : ∀ a, Γ(L, U a)}
    {e' : ∀ a, Γ(L', U a)} (he : ∀ a, IsFrame L (e a)) (he' : ∀ a, IsFrame L' (e' a))
    (h : ∀ (a b : κ) (T : X.left.Opens) (ha : T ≤ U a) (hb : T ≤ U b), IsAffineOpen T →
      ∀ u : Γ(X.left, T),
        L.presheaf.map (homOfLE hb).op (e b) = u • L.presheaf.map (homOfLE ha).op (e a) →
          L'.presheaf.map (homOfLE hb).op (e' b) = u • L'.presheaf.map (homOfLE ha).op (e' a))
    (hL : HasFrames L) (hL' : HasFrames L') :
    chernClass X L' hL' = chernClass X L hL := by
  let O : X.left.Modules := SheafOfModules.unit X.left.ringCatSheaf
  have h1 : IsFrame O (1 : Γ(X.left, ⊤)) := fun W h => by
    show Function.Bijective fun a : Γ(X.left, W) => a * restrictFun h 1
    simp only [map_one, mul_one]
    exact Function.bijective_id
  have hO : HasFrames O := fun _ => ⟨⊤, trivial, _, h1⟩
  let one : ∀ a, Γ(O, U a) := fun a => O.presheaf.map (homOfLE (le_top : U a ≤ ⊤)).op
    (1 : Γ(X.left, ⊤))
  have hone : ∀ a, IsFrame O (one a) := fun a => h1.map le_top
  have heq : ∀ {a b : κ} {T : X.left.Opens} (ha : T ≤ U a) (hb : T ≤ U b) (v : Γ(X.left, T)),
      O.presheaf.map (homOfLE hb).op (one b) = v • O.presheaf.map (homOfLE ha).op (one a) →
        v = 1 := fun ha hb v hv => by
    refine ((h1 _ le_top).1 ?_).symm
    exact (one_smul _ _).trans ((map_map_sections _ _ _).symm.trans
      (hv.trans (congrArg (v • ·) (map_map_sections _ _ _))))
  have h0 : chernClass X O hO = 0 := add_eq_left.1
    (chernClass_eq_add_of_frames hU hone hone (e'' := one)
      (fun a b T ha hb _ u v hu hv => by rw [heq ha hb v hv, mul_one]; exact hu) hone hO hO hO).symm
  rw [chernClass_eq_add_of_frames hU he hone (e'' := e') (fun a b T ha hb hT u v hu hv => ?_) he'
    hL hO hL', h0, add_zero]
  rw [heq ha hb v hv, mul_one]
  exact h a b T ha hb hT u hu

end SameTransitions

end LanglandsSatake

end
