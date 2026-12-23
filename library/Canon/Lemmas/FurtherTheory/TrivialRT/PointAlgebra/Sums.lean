import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarAlgebra
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Factors

/-!
# Central elements move along surfaces in a state sum

A central element of the algebra of a surface may be multiplied to the tensors of a state sum at
each triangle of the surface, and at each edge in which the surface meets an end.

## Main results

* `FurtherTheory.EulerRT.sumAt_eq_of_joined`: the triangle does not matter.
* `FurtherTheory.EulerRT.sum_coord_mul_stateSum`: nor does the edge of an end.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.GraphChoices
  DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

/-- A product of three factors as a function of one of them. -/
theorem exists_word_eq {A : Type*} [Ring A] (w : A) (p : Prop) [Decidable p] (u : Fin 3 → A)
    (i : Fin 3) : ∃ P Q, ∀ x, (w * let v := Function.update u i x
      if p then v 0 * v 1 * v 2 else v 0 * v 2 * v 1) = P * x * Q := by
  by_cases hp : p
  · simp only [if_pos hp]
    fin_cases i
    · exact ⟨w, u 1 * u 2, fun x => by simp [mul_assoc]⟩
    · exact ⟨w * u 0, u 2, fun x => by simp [mul_assoc]⟩
    · exact ⟨w * u 0 * u 1, 1, fun x => by simp [mul_assoc]⟩
  · simp only [if_neg hp]
    fin_cases i
    · exact ⟨w, u 2 * u 1, fun x => by simp [mul_assoc]⟩
    · exact ⟨w * u 0 * u 2, 1, fun x => by simp [mul_assoc]⟩
    · exact ⟨w * u 0, u 1, fun x => by simp [mul_assoc]⟩

variable {K : StratifiedComplex (trivialRTLabel k) 0}

/-- The counit of a multiple of the product around a triangle. -/
def triangleCounit (a : ∀ f : Flag K, Fin f.1.label.rank) (t : SurfaceCell K)
    (z : t.label.carrier) : k :=
  let u (i : Fin 3) : t.label.carrier :=
    t.label.vec (flagIndex a t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))
  t.label.frobenius.counit (z * if K.orient t.cell = 1 then u 0 * u 1 * u 2 else u 0 * u 2 * u 1)

open Classical in
/-- A central element may be multiplied to the tensor of a triangle at each of its edges. -/
theorem sum_coord_mul_triangleCounit (a : ∀ f : Flag K, Fin f.1.label.rank) (f : Flag K)
    {z : f.1.label.carrier} (hz : ∀ x, z * x = x * z) (w : f.1.label.carrier) :
    ∑ x : Fin f.1.label.rank, f.1.label.coord x (z * f.1.label.vec (a f)) *
      triangleCounit (Function.update a f x) f.1 w = triangleCounit a f.1 (z * w) := by
  obtain ⟨t, e, he, hc⟩ := f
  dsimp only at z hz w ⊢
  obtain ⟨v, hv⟩ : ∃ v, t.cell \ e = {v} := card_eq_one.1 (by
    rw [card_sdiff_of_subset he, hc, show t.cell.card = 3 from t.card_eq])
  obtain ⟨i₀, hi₀⟩ : ∃ i, t.cell.orderEmbOfFin t.card_eq i = v := Set.mem_range.1 (by
    rw [range_orderEmbOfFin]
    exact (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1)
  have hei : t.cell.erase (t.cell.orderEmbOfFin t.card_eq i₀) = e := by
    rw [hi₀, erase_eq, ← hv, Finset.sdiff_sdiff_eq_self he]
  let u : Fin 3 → t.label.carrier := fun i =>
    t.label.vec (flagIndex a t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))
  have hu : ∀ x : Fin t.label.rank, (fun i => t.label.vec (flagIndex
      (Function.update a ⟨t, e, he, hc⟩ x) t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))) =
        Function.update u i₀ (t.label.vec x) := fun x => funext fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Function.update_self, hei, flagIndex, dif_pos ⟨he, hc⟩, Function.update_self]
    · rw [Function.update_of_ne hi]
      have hne : t.cell.erase (t.cell.orderEmbOfFin t.card_eq i) ≠ e := fun h =>
        hi ((t.cell.orderEmbOfFin t.card_eq).injective
          (erase_injOn t.cell (orderEmbOfFin_mem _ _ i) (orderEmbOfFin_mem _ _ i₀)
            (h.trans hei.symm)))
      simp only [u, flagIndex]
      split_ifs with h
      · rw [Function.update_of_ne fun hh => hne (congrArg (fun f : Flag K => f.2.1) hh)]
      · rfl
  obtain ⟨P, Q, hPQ⟩ := exists_word_eq w (K.orient t.cell = 1) u i₀
  have hself : u i₀ = t.label.vec (a ⟨t, e, he, hc⟩) := by
    rw [show u i₀ = t.label.vec (flagIndex a t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i₀)))
      from rfl, hei, flagIndex, dif_pos ⟨he, hc⟩]
  have key : ∀ x : Fin t.label.rank, triangleCounit (Function.update a ⟨t, e, he, hc⟩ x) t w =
      t.label.frobenius.counit (P * t.label.vec x * Q) := fun x => by
    rw [← hPQ, ← hu]
    rfl
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range fun x => t.label.coord x (z * t.label.vec (a ⟨t, e, he, hc⟩)) *
    t.label.frobenius.counit (P * t.label.vec x * Q), SurfaceAlgebra.sum_coord_counit]
  have h := hPQ (u i₀)
  rw [Function.update_eq_self] at h
  rw [← hself, ← mul_assoc, ← hz, mul_assoc, mul_assoc z, ← mul_assoc P, ← mul_assoc,
    mul_assoc z, ← h]
  exact congrArg _ (mul_assoc _ _ _).symm

section Links

variable {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  (cin : ObjectColouring M.complex) (cout : ObjectColouring N.complex)

variable (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier)

variable (W) in
/-- The algebras of the strands. -/
abbrev strandAlgebra (f : Flag W.complex) : SurfaceAlgebra k := f.1.label.toSurfaceAlgebra

theorem central_mul (σ : SurfaceLabel k) (x : σ.carrier) :
    (z σ : σ.carrier) * x = x * z σ :=
  (Subalgebra.mem_center_iff.1 (z σ).2 x).symm

open Classical in
include hW in
/-- At an edge inside a surface a central element passes from one triangle to the other. -/
theorem mulFactor_entry_inl (q : SameStrata.EdgePair W.complex)
    (a : ∀ f : Flag W.complex, Fin f.1.label.rank) :
    mulFactor (strandAlgebra W) ⟨q.1.1, q.1.2.2, q.2.2.1, q.2.1⟩ (z q.1.1.label)
        (Link.entry cin cout 0 · (.inl q)) a =
      mulFactor (strandAlgebra W) ⟨q.1.2.1, q.1.2.2, q.2.2.2.1, q.2.1⟩ (z q.1.2.1.label)
        (Link.entry cin cout 0 · (.inl q)) a := by
  obtain ⟨⟨t, t', e⟩, he, ht, ht', ⟨σ, hσ⟩, hlt⟩ := q
  have hne : t' ≠ t := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hl : t'.label = t.label := (exists_isCoface hW.hasFacets he hσ ht').1.trans
    (exists_isCoface hW.hasFacets he hσ ht).1.symm
  have hentry : ∀ a, Link.entry (W := W) cin cout 0 a
      (.inl ⟨(t, t', e), he, ht, ht', ⟨σ, hσ⟩, hlt⟩) =
        t.label.coord (flagIndex a t' e) (t.label.copairingVec (flagIndex a t e)) := fun a => by
    change t.label.coord _ (eulerPow _ 0 * _) = _
    rw [eulerPow_zero, one_mul]
  have hcast : ∀ {σ τ : SurfaceLabel k}, τ = σ → ∀ (i : ℕ) (x : σ.carrier),
      ∑ y : Fin τ.rank, τ.coord i (z τ * τ.vec y) * σ.coord y x = σ.coord i (z σ * x) := by
    rintro _ τ rfl i x
    exact sum_coord_vec_mul_coord τ.toSurfaceAlgebra _ x i
  have h₁ := sum_coord_vec_mul_copairingVec t.label.toSurfaceAlgebra (central_mul z t.label)
    (flagIndex a t e) (flagIndex a t' e)
  have h₂ := hcast hl (flagIndex a t' e) (t.label.copairingVec (flagIndex a t e))
  rw [mulFactor_apply, mulFactor_apply]
  refine Eq.trans (sum_congr rfl fun y _ => ?_) ((h₁.trans h₂.symm).trans
    (sum_congr rfl fun y _ => ?_))
  · refine congrArg₂ (fun (i : ℕ) x => t.label.coord i (z t.label * t.label.vec y) * x)
      (flagIndex_eq a ⟨t, e, ht, he⟩).symm ((hentry _).trans ?_)
    rw [flagIndex_update_of_ne a _ fun h => absurd h hne]
    exact congrArg (fun i => t.label.coord _ (t.label.copairingVec i))
      (flagIndex_update_self a ⟨t, e, ht, he⟩ y)
  · refine congrArg₂ (fun (i : ℕ) x => t'.label.coord i (z t'.label * t'.label.vec y) * x)
      (flagIndex_eq a ⟨t', e, ht', he⟩) (Eq.symm ((hentry _).trans ?_))
    rw [flagIndex_update_of_ne (t := t) a _ fun h => absurd h hne.symm]
    exact congrArg (fun i => t.label.coord i _) (flagIndex_update_self a ⟨t', e, ht', he⟩ y)

variable [Fintype (Link W)]

open Classical in
include hW in
/-- Multiplication at a strand only changes the tensor at its edge. -/
theorem mulFactor_links {l : Link W} {f : Flag W.complex} (h : l.edge = f.2.1)
    (a : ∀ f : Flag W.complex, Fin f.1.label.rank) :
    mulFactor (strandAlgebra W) f (z f.1.label) (fun a => ∏ l, Link.entry cin cout 0 a l) a =
      mulFactor (strandAlgebra W) f (z f.1.label) (Link.entry cin cout 0 · l) a *
        ∏ l' ∈ univ.erase l, Link.entry cin cout 0 a l' := by
  refine Eq.trans (congrArg (fun v => mulFactor (strandAlgebra W) f (z f.1.label) v a)
    (funext fun a => (mul_prod_erase univ _ (mem_univ l)).symm)) ?_
  exact mulFactor_mul (A := strandAlgebra W) _ (fun a y => prod_congr rfl fun l' hl' =>
    Link.entry_update cin cout
      (fun h' => ne_of_mem_erase hl' (Link.edge_injective hW (h'.trans h.symm))) 0 a y) a

open Classical in
include hW in
/-- A central element passes from an edge of the incoming end to its triangle. -/
theorem sum_coord_mul_links_in
    (q : {q : SurfaceCell M.complex × SurfaceCell W.complex // q.1.cell.image W.inMap ⊆ q.2.cell})
    (a : ∀ f : Flag W.complex, Fin f.1.label.rank) :
    ∑ v : Fin q.1.1.label.rank,
        q.1.1.label.coord v (z q.1.1.label * q.1.1.label.vec (cin.1 q.1.1)) *
          ∏ l : Link W, Link.entry (Function.update cin.1 q.1.1 v, cin.2) cout 0 a l =
      mulFactor (strandAlgebra W) (Link.strand hW (.inr (.inl q)))
        (z (Link.strand hW (.inr (.inl q))).1.label) (fun a => ∏ l, Link.entry cin cout 0 a l)
          a := by
  set l₀ : Link W := .inr (.inl q) with hl₀
  have hl : q.1.2.label = q.1.1.label := by
    obtain ⟨-, hc, -⟩ := l₀.spec hW
    exact (exists_isCoface hW.hasFacets hc
      ((hW.label_in q.1.1.cell q.1.1.mem_faces).trans q.1.1.label_eq) q.2).1
  have hcast : ∀ {σ τ : SurfaceLabel k}, τ = σ → ∀ i j : ℕ,
      ∑ v : Fin σ.rank, σ.coord v (z σ * σ.vec j) * τ.coord i (τ.vec v) =
        ∑ y : Fin τ.rank, τ.coord i (z τ * τ.vec y) * τ.coord y (τ.vec j) := by
    rintro _ τ rfl i j
    refine Eq.trans ?_ (sum_coord_vec_mul_coord τ.toSurfaceAlgebra _ _ i).symm
    exact (sum_congr rfl fun v _ => mul_comm _ _).trans
      (sum_apply_vec_mul_coord τ.toSurfaceAlgebra (τ.coord i) _)
  have hother : ∀ v, ∏ l : Link W, Link.entry (Function.update cin.1 q.1.1 v, cin.2) cout 0 a l =
      q.1.2.label.coord (flagIndex a q.1.2 (q.1.1.cell.image W.inMap)) (q.1.2.label.vec v) *
        ∏ l ∈ univ.erase l₀, Link.entry cin cout 0 a l := fun v => by
    rw [← mul_prod_erase univ _ (mem_univ l₀)]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun l hl => ?_)
    · change q.1.2.label.coord _
        (eulerPow _ 0 * q.1.2.label.vec (Function.update cin.1 q.1.1 v _)) = _
      rw [eulerPow_zero, one_mul, Function.update_self]
    · rcases l with q' | q' | q'
      · rfl
      · refine congrArg (fun i : ℕ => q'.1.2.label.coord _ (_ * q'.1.2.label.vec i)) ?_
        have hne : q'.1.1 ≠ q.1.1 := fun h => ne_of_mem_erase hl (Link.edge_injective hW
          (congrArg (fun s : SurfaceCell M.complex => s.cell.image W.inMap) h))
        exact congrArg Fin.val (Function.update_of_ne hne v cin.1)
      · rfl
  rw [mulFactor_links hW cin cout z (l := l₀) rfl]
  simp only [hother, ← mul_assoc, ← sum_mul]
  refine congrArg (· * _) ((hcast hl _ _).trans (Eq.trans ?_ (mulFactor_apply _ _ _ _).symm))
  refine sum_congr rfl fun y _ => congrArg₂ (fun (i : ℕ) x => q.1.2.label.coord i
    (z q.1.2.label * q.1.2.label.vec y) * x) (flagIndex_eq a (l₀.strand hW)) ?_
  change _ = q.1.2.label.coord _ (eulerPow _ 0 * _)
  rw [eulerPow_zero, one_mul]
  exact congrArg (fun i => q.1.2.label.coord i _)
    (flagIndex_update_self a (l₀.strand hW) y).symm

open Classical in
include hW in
/-- A central element passes from an edge of the outgoing end to its triangle. -/
theorem sum_coord_mul_links_out
    (q : {q : SurfaceCell N.complex × SurfaceCell W.complex // q.1.cell.image W.outMap ⊆ q.2.cell})
    (a : ∀ f : Flag W.complex, Fin f.1.label.rank) :
    ∑ v : Fin q.1.1.label.rank,
        q.1.1.label.coord (cout.1 q.1.1) (z q.1.1.label * q.1.1.label.vec v) *
          ∏ l : Link W, Link.entry cin (Function.update cout.1 q.1.1 v, cout.2) 0 a l =
      mulFactor (strandAlgebra W) (Link.strand hW (.inr (.inr q)))
        (z (Link.strand hW (.inr (.inr q))).1.label) (fun a => ∏ l, Link.entry cin cout 0 a l)
          a := by
  set l₀ : Link W := .inr (.inr q) with hl₀
  have hl : q.1.2.label = q.1.1.label := by
    obtain ⟨-, hc, -⟩ := l₀.spec hW
    exact (exists_isCoface hW.hasFacets hc
      ((hW.label_out q.1.1.cell q.1.1.mem_faces).trans q.1.1.label_eq) q.2).1
  have hcast : ∀ {σ τ : SurfaceLabel k}, τ = σ → ∀ i j : ℕ,
      ∑ v : Fin σ.rank, σ.coord j (z σ * σ.vec v) * τ.coord v (τ.copairingVec i) =
        ∑ y : Fin τ.rank, τ.coord i (z τ * τ.vec y) * τ.coord j (τ.copairingVec y) := by
    rintro _ τ rfl i j
    exact (sum_coord_vec_mul_coord τ.toSurfaceAlgebra _ _ j).trans
      (sum_coord_vec_mul_copairingVec τ.toSurfaceAlgebra (central_mul z τ) i j).symm
  have hother : ∀ v, ∏ l : Link W, Link.entry cin (Function.update cout.1 q.1.1 v, cout.2) 0 a l =
      q.1.2.label.coord v
          (q.1.2.label.copairingVec (flagIndex a q.1.2 (q.1.1.cell.image W.outMap))) *
        ∏ l ∈ univ.erase l₀, Link.entry cin cout 0 a l := fun v => by
    rw [← mul_prod_erase univ _ (mem_univ l₀)]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun l hl => ?_)
    · change q.1.2.label.coord (Function.update cout.1 q.1.1 v _) (eulerPow _ 0 * _) = _
      rw [eulerPow_zero, one_mul, Function.update_self]
    · rcases l with q' | q' | q'
      · rfl
      · rfl
      · refine congrArg (fun i : ℕ => q'.1.2.label.coord i _) ?_
        have hne : q'.1.1 ≠ q.1.1 := fun h => ne_of_mem_erase hl (Link.edge_injective hW
          (congrArg (fun s : SurfaceCell N.complex => s.cell.image W.outMap) h))
        exact congrArg Fin.val (Function.update_of_ne hne v cout.1)
  rw [mulFactor_links hW cin cout z (l := l₀) rfl]
  simp only [hother, ← mul_assoc, ← sum_mul]
  refine congrArg (· * _) ((hcast hl _ _).trans (Eq.trans ?_ (mulFactor_apply _ _ _ _).symm))
  refine sum_congr rfl fun y _ => congrArg₂ (fun (i : ℕ) x => q.1.2.label.coord i
    (z q.1.2.label * q.1.2.label.vec y) * x) (flagIndex_eq a (l₀.strand hW)) ?_
  change _ = q.1.2.label.coord _ (eulerPow _ 0 * _)
  rw [eulerPow_zero, one_mul]
  exact congrArg (fun i => q.1.2.label.coord _ (q.1.2.label.copairingVec i))
    (flagIndex_update_self a (l₀.strand hW) y).symm

variable [Fintype (SurfaceCell W.complex)] [Fintype (Flag W.complex)]
  {F : (∀ f : Flag W.complex, Fin f.1.label.rank) → k}
  (hF : ∀ a a', (∀ (f : Flag W.complex) (e : LineCell W.complex), f.2.1 = e.cell → a f = a' f) →
    F a = F a') (n : SurfaceCell W.complex → ℤ)

variable (F) in
open Classical in
/-- The state sum with a central element at a triangle. -/
def sumAt (t : SurfaceCell W.complex) : k :=
  ∑ a, F a * (triangleCounit a t (z t.label * eulerPow t.label (n t)) *
    ∏ t' ∈ univ.erase t, triangleWeightWith a t' (n t')) * ∏ l : Link W, Link.entry cin cout 0 a l

open Classical in
include hF in
/-- A central element passes from each edge of a triangle to the triangle. -/
theorem sum_mulFactor_links (f : Flag W.complex)
    (hf : ∃ σ, W.complex.label f.2.1 = some ⟨2, σ⟩) :
    ∑ a, F a * (∏ t, triangleWeightWith a t (n t)) * mulFactor (strandAlgebra W) f (z f.1.label)
      (fun a => ∏ l, Link.entry cin cout 0 a l) a = sumAt cin cout z F n f.1 := by
  refine (sum_mul_mulFactor (A := strandAlgebra W) f _ _ _).trans
    (sum_congr rfl fun a _ => congrArg (· * _) ?_)
  have hline : ∀ y, F (Function.update a f y) = F a := fun y => hF _ _ fun g e hg => by
    refine Function.update_of_ne (fun h => ?_) _ _
    obtain ⟨σ, hσ⟩ := hf
    have h' := e.label_eq
    rw [← hg, h, hσ] at h'
    exact absurd (Sigma.ext_iff.1 (Option.some.inj h')).1 (by simp)
  rw [← sum_coord_mul_triangleCounit a f (central_mul z f.1.label), mul_comm (F a), sum_mul,
    sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [hline, ← mul_prod_erase univ _ (mem_univ f.1),
    prod_congr rfl fun t ht => triangleWeightWith_update x (ne_of_mem_erase ht) (n t)]
  change _ * (F a * (triangleCounit _ _ _ * _)) = _
  ring

open Classical in
include hW hF in
/-- A central element passes over an edge inside a surface. -/
theorem sumAt_eq_of_edgePair (q : SameStrata.EdgePair W.complex) :
    sumAt cin cout z F n q.1.1 = sumAt cin cout z F n q.1.2.1 := by
  have h₁ := sum_mulFactor_links cin cout z hF n ⟨q.1.1, q.1.2.2, q.2.2.1, q.2.1⟩ q.2.2.2.2.1
  have h₂ := sum_mulFactor_links cin cout z hF n ⟨q.1.2.1, q.1.2.2, q.2.2.2.1, q.2.1⟩ q.2.2.2.2.1
  refine h₁.symm.trans (Eq.trans (sum_congr rfl fun a _ => congrArg _ ?_) h₂)
  exact (mulFactor_links hW cin cout z (l := .inl q) rfl a).trans ((congrArg (· * _)
    (mulFactor_entry_inl hW cin cout z q a)).trans
      (mulFactor_links hW cin cout z (l := .inl q) rfl a).symm)

include hW hF in
/-- A central element may act at each triangle of a surface. -/
theorem sumAt_eq_of_joined {t t' : SurfaceCell W.complex} (h : SurfaceJoined W.complex ∅ t t') :
    sumAt cin cout z F n t = sumAt cin cout z F n t' := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨e, σ, -, hb, hc, he, hσ⟩ := hbc
    refine ih.trans ?_
    rcases lt_trichotomy ((b.cell \ e).sum id) ((c.cell \ e).sum id) with h | h | h
    · exact sumAt_eq_of_edgePair hW cin cout z hF n ⟨(b, c, e), he, hb, hc, ⟨σ, hσ⟩, h⟩
    · exact congrArg _ (SameStrata.cell_eq_of_sum_sdiff_eq he hb hc h)
    · exact (sumAt_eq_of_edgePair hW cin cout z hF n ⟨(c, b, e), he, hc, hb, ⟨σ, hσ⟩, h⟩).symm

end Links

section StateSum

variable {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  (cin : ObjectColouring M.complex) (cout : ObjectColouring N.complex)
  (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier)
  [IsEmpty (PointVertex W.complex)] (c : GraphChoices W.complex)
  (hc : ∀ z, z.1.1 ∈ (c.anchor z).cell ∧ (c.anchor z).label = z.1.2)

open Classical in
include hW hc in
/-- The state sum does not see whether a central element acts on the incoming or the outgoing
edge of a surface. -/
theorem sum_coord_mul_stateSum {s : SurfaceCell M.complex} {s' : SurfaceCell N.complex}
    {t t' : SurfaceCell W.complex} (hs : s.cell.image W.inMap ⊆ t.cell)
    (hs' : s'.cell.image W.outMap ⊆ t'.cell) (h : SurfaceJoined W.complex ∅ t t') :
    ∑ v : Fin s.label.rank, s.label.coord v (z s.label * s.label.vec (cin.1 s)) *
        c.stateSum W.inMap W.outMap (Function.update cin.1 s v, cin.2) cout =
      ∑ v : Fin s'.label.rank, s'.label.coord (cout.1 s') (z s'.label * s'.label.vec v) *
        c.stateSum W.inMap W.outMap cin (Function.update cout.1 s' v, cout.2) := by
  have hfin : ∀ K : StratifiedComplex (trivialRTLabel k) 0,
      Finite (∀ f : Flag K, Fin f.1.label.rank) ∧ Finite (∀ i : Incidence K, Fin i.1.label.rank) :=
    fun K => ⟨inferInstance, inferInstance⟩
  have := (finite_cells W.complex M.complex W.inMap).2.1
  have := Fintype.ofFinite (Flag W.complex)
  have := (hfin W.complex).2
  have := Fintype.ofFinite (∀ i : Incidence W.complex, Fin i.1.label.rank)
  have := (finite_cells W.complex M.complex W.inMap).1
  have := Fintype.ofFinite (SurfaceCell W.complex)
  have := finite_link W
  have := Fintype.ofFinite (Link W)
  let n (t : SurfaceCell W.complex) : ℤ := if IsFirst t then characteristic t else 0
  let F (a : ∀ f : Flag W.complex, Fin f.1.label.rank) : k :=
    ∑ᶠ x : {x // IsLineState W cin cout x},
      ∏ᶠ e : LineCell W.complex, c.edgeMatrix a e (x.1 e 1) (x.1 e 0)
  have hF : ∀ a a', (∀ (f : Flag W.complex) (e : LineCell W.complex), f.2.1 = e.cell → a f = a' f) →
      F a = F a' := fun a a' h => by
    simp only [F]
    rw [← sum_edgeFactor_eq_finsum hW, ← sum_edgeFactor_eq_finsum hW]
    exact sum_congr rfl fun x _ => c.edgeFactor_congr cin cout h x
  have key : ∀ i j, i.2 = cin.2 → j.2 = cout.2 → c.stateSum W.inMap W.outMap i j =
      c.regionWeight M.complex N.complex W.inMap W.outMap *
        ∑ a, F a * (∏ t, triangleWeightWith a t (n t)) * ∏ l : Link W, Link.entry i j 0 a l := by
    rintro ⟨i, i'⟩ ⟨j, j'⟩ rfl rfl
    rw [stateSum_eq_finsum_links hW _ _ c hc, finsum_eq_sum_of_fintype]
    refine congrArg _ (sum_congr rfl fun a _ => ?_)
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, mul_assoc]
    rfl
  have hswap : ∀ {m : ℕ} (x : Fin m → k)
      (y : Fin m → (∀ f : Flag W.complex, Fin f.1.label.rank) → k),
      ∑ v, x v * (c.regionWeight M.complex N.complex W.inMap W.outMap *
        ∑ a, F a * (∏ t, triangleWeightWith a t (n t)) * y v a) =
      c.regionWeight M.complex N.complex W.inMap W.outMap *
        ∑ a, F a * (∏ t, triangleWeightWith a t (n t)) * ∑ v, x v * y v a := fun x y => by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by ring
  have hin := fun v => key (Function.update cin.1 s v, cin.2) cout rfl rfl
  have hout := fun v => key cin (Function.update cout.1 s' v, cout.2) rfl rfl
  simp only [hin, hout, hswap]
  refine congrArg _ ?_
  have h₁ : _ = sumAt cin cout z F n t := sum_mulFactor_links cin cout z hF n
    (Link.strand hW (.inr (.inl ⟨(s, t), hs⟩))) (Link.spec hW (.inr (.inl ⟨(s, t), hs⟩))).2.2
  have h₂ : _ = sumAt cin cout z F n t' := sum_mulFactor_links cin cout z hF n
    (Link.strand hW (.inr (.inr ⟨(s', t'), hs'⟩))) (Link.spec hW (.inr (.inr ⟨(s', t'), hs'⟩))).2.2
  have h₃ := sumAt_eq_of_joined hW cin cout z hF n h
  have h₄ := sum_coord_mul_links_in hW cin cout z ⟨(s, t), hs⟩
  have h₅ := sum_coord_mul_links_out hW cin cout z ⟨(s', t'), hs'⟩
  dsimp only at h₄ h₅
  simp only [h₄, h₅]
  exact h₁.trans (h₃.trans h₂.symm)

end StateSum

end FurtherTheory.EulerRT
