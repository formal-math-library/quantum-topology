/-
Sums over the splittings of a list.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramedProduct
import Mathlib.Data.List.Perm.Basic

/-!
# Splittings and connected parts

## Main results

* `Homfly.TorusKnot.sum_splits_connectedPart`: connected parts recover the function.
* `Homfly.TorusKnot.eq_connectedPart`: they are the only such functions when `M [] = 1`.
* `Homfly.TorusKnot.sum_splits_assoc`: two successive splittings in either order.
* `Homfly.TorusKnot.connectedPart_hom_cons`: the connected parts of one homomorphism relative to
  another.
* `Homfly.TorusKnot.cumulant_perm`, `Homfly.TorusKnot.cumulant_exchange`: the symmetry of the
  cumulants of a symmetric function.
-/

noncomputable section

namespace Homfly.TorusKnot

variable {α A B : Type*}

/-- The sum of `F` over the splittings of a list. -/
def splitSum [AddCommMonoid B] (L : List α) (F : List α → List α → B) : B :=
  ((splits L).map fun S => F S.1 S.2).sum

/-- The only splitting of the empty list. -/
@[simp]
theorem splitSum_nil [AddCommMonoid B] (F : List α → List α → B) :
    splitSum ([] : List α) F = F [] [] := by
  simp [splitSum, splits]

/-- The first member goes to either side. -/
@[simp]
theorem splitSum_cons [AddCommMonoid B] (x : α) (L : List α) (F : List α → List α → B) :
    splitSum (x :: L) F =
      splitSum L (fun S T => F (x :: S) T) + splitSum L (fun S T => F S (x :: T)) := by
  simp only [splitSum, splits]
  induction splits L with
  | nil => simp
  | cons S M ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih]
    abel

/-- Sums over splittings agree when the terms do. -/
theorem splitSum_congr [AddCommMonoid B] {L : List α} {F G : List α → List α → B}
    (h : ∀ S T, S.length + T.length = L.length → F S T = G S T) : splitSum L F = splitSum L G :=
  congrArg List.sum (List.map_congr_left fun _ hS => h _ _ (length_of_mem_splits hS))

/-- Sums over splittings add. -/
theorem splitSum_add [AddCommMonoid B] (L : List α) (F G : List α → List α → B) :
    splitSum L (fun S T => F S T + G S T) = splitSum L F + splitSum L G := by
  induction L generalizing F G with
  | nil => simp
  | cons x L ih => simp only [splitSum_cons, ih]; abel

/-- Additive maps pass through sums over splittings. -/
theorem map_splitSum {C : Type*} [AddCommMonoid B] [AddCommMonoid C] (φ : B →+ C) (L : List α)
    (F : List α → List α → B) : φ (splitSum L F) = splitSum L fun S T => φ (F S T) := by
  induction L generalizing F with
  | nil => simp
  | cons x L ih => simp only [splitSum_cons, map_add, ih]

/-- A factor passes through a sum over splittings. -/
theorem mul_splitSum [NonUnitalNonAssocSemiring B] (c : B) (L : List α)
    (F : List α → List α → B) : c * splitSum L F = splitSum L fun S T => c * F S T :=
  map_splitSum (AddMonoidHom.mulLeft c) L F

/-- A factor on the right passes through a sum over splittings. -/
theorem splitSum_mul [NonUnitalNonAssocSemiring B] (c : B) (L : List α)
    (F : List α → List α → B) : splitSum L F * c = splitSum L fun S T => F S T * c :=
  map_splitSum (AddMonoidHom.mulRight c) L F

/-- Sums over splittings commute with finite sums. -/
theorem splitSum_finset [AddCommMonoid B] {ι : Type*} (s : Finset ι) (L : List α)
    (F : ι → List α → List α → B) :
    splitSum L (fun S T => ∑ i ∈ s, F i S T) = ∑ i ∈ s, splitSum L (F i) := by
  induction L generalizing F with
  | nil => simp
  | cons x L ih => simp only [splitSum_cons, ih, Finset.sum_add_distrib]

/-- The splittings of the image of a list. -/
theorem splitSum_map [AddCommMonoid B] {γ : Type*} (e : γ → α) (L : List γ)
    (F : List α → List α → B) :
    splitSum (L.map e) F = splitSum L fun S T => F (S.map e) (T.map e) := by
  induction L generalizing F with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, splitSum_cons, ih]

/-- The two sides of a splitting may be exchanged. -/
theorem splitSum_swap [AddCommMonoid B] (L : List α) (F : List α → List α → B) :
    splitSum L (fun S T => F T S) = splitSum L F := by
  induction L generalizing F with
  | nil => simp
  | cons x L ih =>
    rw [splitSum_cons, splitSum_cons, ← ih fun S T => F (x :: S) T,
      ← ih fun S T => F S (x :: T)]
    exact add_comm _ _

/-- Two successive splittings in either order. -/
theorem sum_splits_assoc [AddCommMonoid B] (L : List α) (F : List α → List α → List α → B) :
    splitSum L (fun S T => splitSum T fun U W => F S U W) =
      splitSum L (fun V W => splitSum V fun S U => F S U W) := by
  induction L generalizing F with
  | nil => simp
  | cons x L ih =>
    simp only [splitSum_cons, splitSum_add, ih]
    abel

/-- Only the empty splitting has an empty second list. -/
theorem splitSum_right_nil [AddCommMonoid B] (L : List α) (F : List α → List α → B)
    (h : ∀ S T, T ≠ [] → F S T = 0) : splitSum L F = F L [] := by
  induction L generalizing F with
  | nil => simp
  | cons x L ih =>
    rw [splitSum_cons, ih _ fun S T hT => h _ T hT, ih _ fun S T _ => h _ _ (by simp),
      h L [x] (by simp), add_zero]

/-- Only the empty splitting has an empty first list. -/
theorem splitSum_left_nil [AddCommMonoid B] (L : List α) (F : List α → List α → B)
    (h : ∀ S T, S ≠ [] → F S T = 0) : splitSum L F = F [] L := by
  rw [← splitSum_swap]
  exact splitSum_right_nil L _ fun S T hT => h T S hT

variable [CommRing A]

/-- The defining equation of the connected part. -/
theorem connectedPart_eq (D M : List α → A) (K : List α) :
    connectedPart D M K =
      D K - splitSum K fun S T => if T = [] then 0 else connectedPart D M S * M T := by
  rw [connectedPart]
  congr 1
  simp only [dite_eq_ite]
  exact congrArg List.sum (List.attach_map_val (l := splits K) (f := fun S =>
    if S.2 = [] then 0 else connectedPart D M S.1 * M S.2))

/-- Connected parts recover the function. -/
theorem sum_splits_connectedPart (D M : List α → A) (hM : M [] = 1) (K : List α) :
    splitSum K (fun S T => connectedPart D M S * M T) = D K := by
  have h := connectedPart_eq D M K
  have h2 : splitSum K (fun S T => connectedPart D M S * M T) =
      splitSum K (fun S T => if T = [] then connectedPart D M S * M T else 0) +
        splitSum K fun S T => if T = [] then 0 else connectedPart D M S * M T := by
    rw [← splitSum_add]
    exact splitSum_congr fun S T _ => by split_ifs <;> simp
  rw [h2, splitSum_right_nil K _ fun S T hT => if_neg hT, if_pos rfl, hM, mul_one, h,
    sub_add_cancel]

/-- Only the connected parts recover the function. -/
theorem eq_connectedPart {D M : List α → A} (hM : M [] = 1) {X : List α → A}
    (hX : ∀ K, splitSum K (fun S T => X S * M T) = D K) (K : List α) :
    X K = connectedPart D M K := by
  induction hn : K.length using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    have h2 : splitSum K (fun S T => X S * M T) =
        splitSum K (fun S T => if T = [] then X S * M T else 0) +
          splitSum K fun S T => if T = [] then 0 else X S * M T := by
      rw [← splitSum_add]
      exact splitSum_congr fun S T _ => by split_ifs <;> simp
    rw [hX K, splitSum_right_nil K _ fun S T hT => if_neg hT, if_pos rfl, hM, mul_one] at h2
    rw [connectedPart_eq, h2, eq_sub_iff_add_eq]
    refine congrArg₂ _ rfl (splitSum_congr fun S T hST => ?_)
    split_ifs with hT
    · rfl
    · rw [ih S.length (by have := List.length_pos_iff.2 hT; omega) S rfl]

/-- The connected part commutes with homomorphisms of rings. -/
theorem map_connectedPart {C : Type*} [CommRing C] (φ : A →+* C) (D M : List α → A) (hM : M [] = 1)
    (K : List α) :
    φ (connectedPart D M K) = connectedPart (fun S => φ (D S)) (fun S => φ (M S)) K := by
  refine eq_connectedPart (X := fun S => φ (connectedPart D M S)) (by rw [hM, map_one])
    (fun L => ?_) K
  rw [← congrArg φ (sum_splits_connectedPart D M hM L)]
  simp only [← map_mul]
  exact (map_splitSum φ.toAddMonoidHom L _).symm

/-- Cumulants recover the function. -/
theorem sum_splits_cumulant (G : List α → A) (hG : G [] = 1) (m : α) (K : List α) :
    splitSum K (fun S T => cumulant G m S * G T) = G (m :: K) :=
  sum_splits_connectedPart _ G hG K

/-- Two members at the front are in one connected part or in two. -/
theorem sum_splits_cumulant_two {A : Type*} [CommRing A] (G : List α → A) (hG : G [] = 1)
    (x y : α) (K : List α) :
    splitSum K (fun S T => (cumulant G x (y :: S) +
      splitSum S fun U W => cumulant G x U * cumulant G y W) * G T) = G (x :: y :: K) := by
  rw [← sum_splits_cumulant G hG x (y :: K), splitSum_cons]
  have h2 : splitSum K (fun S T => cumulant G x S * G (y :: T)) =
      splitSum K fun S T => (splitSum S fun U W => cumulant G x U * cumulant G y W) * G T := by
    simp only [← sum_splits_cumulant G hG y, mul_splitSum, splitSum_mul, ← mul_assoc]
    exact sum_splits_assoc K fun S U W => cumulant G x S * cumulant G y U * G W
  rw [h2, ← splitSum_add]
  exact splitSum_congr fun S T _ => add_mul _ _ _

/-- Sums of symmetric terms over splittings do not depend on the order of the list. -/
theorem splitSum_perm [AddCommMonoid B] {L L' : List α} (h : L.Perm L')
    {F : List α → List α → B}
    (hF : ∀ S S' T T', S.Perm S' → T.Perm T' → F S T = F S' T') :
    splitSum L F = splitSum L' F := by
  induction h generalizing F with
  | nil => rfl
  | cons x _ ih =>
    rw [splitSum_cons, splitSum_cons,
      ih fun S S' T T' hS hT => hF _ _ _ _ (hS.cons x) hT,
      ih fun S S' T T' hS hT => hF _ _ _ _ hS (hT.cons x)]
  | swap x y l =>
    simp only [splitSum_cons]
    rw [splitSum_congr (F := fun S T => F (y :: x :: S) T) (G := fun S T => F (x :: y :: S) T)
      (fun S T _ => hF _ _ _ _ (List.Perm.swap x y S) (List.Perm.refl T)),
      splitSum_congr (F := fun S T => F S (y :: x :: T)) (G := fun S T => F S (x :: y :: T))
      (fun S T _ => hF _ _ _ _ (List.Perm.refl S) (List.Perm.swap x y T))]
    abel
  | trans _ _ ih1 ih2 => exact (ih1 hF).trans (ih2 hF)

/-- The cumulants of a symmetric function do not depend on the order of the list. -/
theorem cumulant_perm (G : List α → A) (hG : ∀ L L' : List α, L.Perm L' → G L = G L') (m : α)
    {K K' : List α} (h : K.Perm K') : cumulant G m K = cumulant G m K' := by
  induction hn : K.length using Nat.strong_induction_on generalizing K K' with
  | _ n ih =>
    rw [cumulant, cumulant, connectedPart_eq, connectedPart_eq _ _ K', hG _ _ (h.cons m)]
    set F := fun S T : List α => if T = [] then 0 else
      connectedPart (fun S => G (m :: S)) G S * G T with hF
    set F' := fun S T : List α => if S.length < n then F S T else 0 with hF'
    have hlt : ∀ S T : List α, S.length + T.length = n → F S T = F' S T := fun S T hl => by
      rcases eq_or_ne T [] with rfl | hT
      · simp [hF, hF']
      · simp only [hF']
        rw [if_pos (by have := List.length_pos_iff.2 hT; omega)]
    rw [splitSum_congr (F := F) (G := F') fun S T hl => hlt S T (hn ▸ hl),
      splitSum_congr (L := K') (F := F) (G := F') fun S T hl =>
        hlt S T (by rw [hl, ← h.length_eq, hn]),
      splitSum_perm h]
    intro S S' T T' hS hT
    simp only [hF', hF, hS.length_eq]
    split_ifs with h1 h2 h3 h3
    · rfl
    · exact absurd (List.nil_perm.1 (h2 ▸ hT)) h3
    · exact absurd (List.perm_nil.1 (h3 ▸ hT)) h2
    · exact congrArg₂ _ (ih S.length (hS.length_eq ▸ h1) hS rfl) (hG _ _ hT)
    · rfl

/-- The distinguished member of a cumulant may be exchanged with another one. -/
theorem cumulant_exchange {A : Type*} [CommRing A] (G : List α → A) (hG1 : G [] = 1) (x y : α)
    (hG : ∀ K, G (x :: y :: K) = G (y :: x :: K)) (K : List α) :
    cumulant G x (y :: K) = cumulant G y (x :: K) := by
  have hX : ∀ S : List α, cumulant G x (y :: S) + splitSum S (fun U W =>
      cumulant G x U * cumulant G y W) = cumulant G y (x :: S) + splitSum S (fun U W =>
        cumulant G y U * cumulant G x W) := fun S =>
    (eq_connectedPart (D := fun K => G (x :: y :: K)) hG1
      (X := fun S => cumulant G x (y :: S) + splitSum S fun U W =>
        cumulant G x U * cumulant G y W) (sum_splits_cumulant_two G hG1 x y) S).trans
    (eq_connectedPart (D := fun K => G (x :: y :: K)) hG1
      (X := fun S => cumulant G y (x :: S) + splitSum S fun U W =>
        cumulant G y U * cumulant G x W)
      (fun L => (sum_splits_cumulant_two G hG1 y x L).trans (hG L).symm) S).symm
  have h := hX K
  rw [← splitSum_swap K fun U W => cumulant G x U * cumulant G y W] at h
  simp only [mul_comm (cumulant G x _)] at h
  exact add_right_cancel h

/-- The recursion of the connected parts of one homomorphism relative to another. -/
theorem connectedPart_hom_cons {A B : Type*} [CommRing A] [CommRing B] (φ ψ : A →+* B)
    (G : List α → A) (hG : G [] = 1) (x : α) (K : List α) :
    connectedPart (fun L => φ (G L)) (fun L => ψ (G L)) (x :: K) = splitSum K fun U W =>
      (φ (cumulant G x U) - ψ (cumulant G x U)) *
        connectedPart (fun L => φ (G L)) (fun L => ψ (G L)) W := by
  set P := connectedPart (fun L => φ (G L)) (fun L => ψ (G L)) with hP
  have h1 : ψ (G []) = 1 := by rw [hG, map_one]
  set D : List α → B := fun L =>
    φ (G (x :: L)) - splitSum L fun U T => P U * ψ (G (x :: T)) with hD
  refine (eq_connectedPart (D := D) (M := fun L => ψ (G L)) (X := fun U => P (x :: U)) h1
    (fun L => ?_) K).trans (eq_connectedPart (D := D) (M := fun L => ψ (G L))
      (X := fun U => splitSum U fun V W => (φ (cumulant G x V) - ψ (cumulant G x V)) * P W) h1
      (fun L => ?_) K).symm
  · have h := sum_splits_connectedPart (fun L => φ (G L)) (fun L => ψ (G L)) h1 (x :: L)
    rw [splitSum_cons] at h
    exact eq_sub_of_add_eq h
  · rw [hD, eq_sub_iff_add_eq]
    have hφ : ∀ L, φ (G L) = splitSum L fun U T => P U * ψ (G T) := fun L =>
      (sum_splits_connectedPart (fun L => φ (G L)) (fun L => ψ (G L)) h1 L).symm
    have hψ : ∀ (L : List α), ψ (G (x :: L)) =
        splitSum L fun V W => ψ (cumulant G x V) * ψ (G W) := fun L => by
      rw [← sum_splits_cumulant G hG x L]
      simp only [← map_mul]
      exact map_splitSum ψ.toAddMonoidHom L _
    have hx : φ (G (x :: L)) = splitSum L fun V W => φ (cumulant G x V) * φ (G W) := by
      rw [← sum_splits_cumulant G hG x L]
      simp only [← map_mul]
      exact map_splitSum φ.toAddMonoidHom L _
    have e : ∀ V W : List α, φ (cumulant G x V) * φ (G W) =
        (φ (cumulant G x V) - ψ (cumulant G x V)) * φ (G W) +
          ψ (cumulant G x V) * φ (G W) := fun V W => by ring
    rw [hx]
    simp only [e, splitSum_add]
    congr 1
    · simp only [hφ, mul_splitSum, splitSum_mul, ← mul_assoc]
      exact (sum_splits_assoc L fun V W T =>
        (φ (cumulant G x V) - ψ (cumulant G x V)) * P W * ψ (G T)).symm
    · simp only [hψ, hφ, mul_splitSum, ← mul_assoc]
      rw [sum_splits_assoc L fun U V W => P U * ψ (cumulant G x V) * ψ (G W),
        sum_splits_assoc L fun V U W => ψ (cumulant G x V) * P U * ψ (G W)]
      refine splitSum_congr fun V W _ => ?_
      rw [← splitSum_swap]
      exact splitSum_congr fun U T _ => by ring

end Homfly.TorusKnot
