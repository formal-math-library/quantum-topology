/-
Lemmas only: pushes of tongues keep the class of the lattice curve.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.SquareMove
import Canon.Lemmas.FloerLinks.Detection.Tongue.Push
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary

/-!
# Tongues keep the class of the curve

A lattice curve is *in the class* of a link (`FloerLinks.Detection.HasCurveClass`) if lists of
its successive vertices, one for each component, are a lattice link of which the link is the
class.  A push of a tongue replaces an edge by the three other sides of a square, so the curve
stays in the class, and so it does along a tongue path.
-/

open scoped Manifold
open Grid.Cubical PolyLink

namespace FloerLinks.Detection

variable {l : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {L : Knot.Link 𝓘(ℝ, R3) R3 l}

/-- The link is the class of the curve, its components following the successor. -/
def HasCurveClass (S : Finset Vertex) (next : Equiv.Perm Vertex)
    (L : Knot.Link 𝓘(ℝ, R3) R3 l) : Prop :=
  ∃ P : Fin l → List Vertex, IsLatticeLink P ∧ (∀ v, v ∈ S ↔ ∃ i, v ∈ P i) ∧
    (∀ i, ∀ e ∈ (P i).zip ((P i).rotate 1), next e.1 = e.2) ∧
    Knot.IsRoundedBy (latticeLink P) L

/-- Loops of successive vertices near which the link lies give the class of the curve. -/
theorem hasCurveClass_of_nearIso {m : Fin l → ℕ} {u : (i : Fin l) → Fin (m i + 1) → Vertex}
    (hu : ∀ i j r r', u i r = u j r' → i = j) (hinj : ∀ i, Function.Injective (u i))
    (hadj : ∀ i r, Adjacent (u i r) (u i (r + 1))) (hm : ∀ i, 2 ≤ m i)
    (hS : ∀ v, v ∈ S ↔ ∃ i r, u i r = v) (hnext : ∀ i r, next (u i r) = u i (r + 1))
    (hL : Knot.NearIso (fun i => Diagram.polygonLoop fun r => latticePoint (u i r)) L) :
    HasCurveClass S next L := by
  have hedge : ∀ i, ∀ e ∈ (List.ofFn (u i)).zip ((List.ofFn (u i)).rotate 1),
      ∃ r, e = (u i r, u i (r + 1)) := fun i e he => by
    have := List.mem_map_of_mem (f := Prod.map latticePoint latticePoint) he
    rw [← edgeList_map_latticePoint, List.map_ofFn, Knot.edgeList_ofFn', List.mem_ofFn] at this
    obtain ⟨r, hr⟩ := this
    simp only [Prod.map, Function.comp_apply, Prod.mk.injEq] at hr
    exact ⟨r, Prod.ext (latticePoint_injective hr.1.symm) (latticePoint_injective hr.2.symm)⟩
  refine ⟨fun i => List.ofFn (u i), ⟨fun i => ?_, fun i => List.nodup_ofFn.2 (hinj i),
    fun i j hij v hv hv' => ?_, fun i e he => ?_⟩, fun v => ?_, fun i e he => ?_, ?_⟩
  · simpa using hm i
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hv
    obtain ⟨r', hr'⟩ := List.mem_ofFn.1 hv'
    exact hij (hu _ _ _ _ hr'.symm)
  · obtain ⟨r, rfl⟩ := hedge i e he
    exact hadj i r
  · simp only [hS, List.mem_ofFn]
  · obtain ⟨r, rfl⟩ := hedge i e he
    exact hnext i r
  · have := Knot.isRoundedBy_ofFn
      (v := fun i r => latticePoint (u i r)) (fun i => latticePoint_injective.comp (hinj i)) hL
    have e : latticeLink (fun i => List.ofFn (u i)) =
        fun i => List.ofFn fun r => latticePoint (u i r) := funext fun i => List.map_ofFn
    rwa [e]

/-- The class of an embedded polygonal link is the class of the paths along its vertices. -/
theorem nearIso_of_isRoundedBy {m : Fin l → ℕ} {v : (i : Fin l) → Fin (m i + 1) → R3}
    (hv : ∀ i, Function.Injective (v i)) (hP : PolyLink.Embedded fun i => List.ofFn (v i))
    (hL : Knot.IsRoundedBy (fun i => List.ofFn (v i)) L) :
    Knot.NearIso (fun i => Diagram.polygonLoop (v i)) L := by
  have hpts := Knot.injOn_polygonPoint hv hP
  obtain ⟨δ, hδ, hloc⟩ := Diagram.exists_locDir_polygonLoop hpts
  obtain ⟨ρ, hρ, ε, hε, H⟩ := Diagram.PD.exists_forall_isotopic_of_isNear_polygonLoop hpts
  obtain ⟨L₀, hL₀⟩ := Knot.Link.exists_isNear
    (fun i => Diagram.continuous_polygonLoop _) (fun i => Diagram.polygonLoop_periodic _)
    hδ (Diagram.polygonLoop_injective hpts) hloc hρ hε
  have hn : Knot.NearIso (fun i => Diagram.polygonLoop (v i)) L₀ :=
    ⟨ρ, hρ, ε, hε, fun L' hL' => H L' L₀ hL' hL₀⟩
  exact hn.isotopic ((Knot.isRoundedBy_ofFn hv hn).isotopic hL hP)

/-- A curve in the class of a link has loops of successive vertices with the link near them. -/
theorem HasCurveClass.exists_nearIso (h : HasCurveClass S next L) :
    ∃ (m : Fin l → ℕ) (u : (i : Fin l) → Fin (m i + 1) → Vertex),
      (∀ i j r r', u i r = u j r' → i = j) ∧ (∀ i, Function.Injective (u i)) ∧
      (∀ i r, Adjacent (u i r) (u i (r + 1))) ∧ (∀ i, 2 ≤ m i) ∧
      (∀ v, v ∈ S ↔ ∃ i r, u i r = v) ∧ (∀ i r, next (u i r) = u i (r + 1)) ∧
      Knot.NearIso (fun i => Diagram.polygonLoop fun r => latticePoint (u i r)) L := by
  obtain ⟨P, hP, hS, hnext, hL⟩ := h
  choose m hm using fun i => Nat.exists_eq_add_of_le' (hP.three_le i)
  let u : (i : Fin l) → Fin (m i + 2 + 1) → Vertex :=
    fun i r => (P i).get (r.cast (hm i).symm)
  have hu : ∀ i, List.ofFn (u i) = P i := fun i =>
    List.ext_getElem (by simp [hm i]) fun r h₁ h₂ => by rw [List.getElem_ofFn]; rfl
  have hinj : ∀ i, Function.Injective (u i) := fun i =>
    (hP.nodup i).injective_get.comp (Fin.cast_injective _)
  have hedge : ∀ i r, (u i r, u i (r + 1)) ∈ (P i).zip ((P i).rotate 1) := fun i r => by
    rw [← List.mem_map_of_injective (latticePoint_injective.prodMap latticePoint_injective),
      ← edgeList_map_latticePoint, ← hu i, List.map_ofFn]
    exact Knot.ofFn_edge (fun r => latticePoint (u i r)) r
  have hvi : ∀ i, Function.Injective fun r => latticePoint (u i r) :=
    fun i => latticePoint_injective.comp (hinj i)
  have hlink : (fun i => List.ofFn fun r => latticePoint (u i r)) = latticeLink P := by
    funext i
    rw [latticeLink, ← hu i, List.map_ofFn]
    rfl
  refine ⟨fun i => m i + 2, u, fun i j r r' e => ?_, hinj, fun i r => hP.adjacent i _ (hedge i r),
    fun i => show 2 ≤ m i + 2 by omega, fun v => ?_, fun i r => hnext i _ (hedge i r), ?_⟩
  · by_contra hij
    exact hP.disjoint i j hij (u i r) (List.get_mem _ _) (e ▸ List.get_mem _ _)
  · rw [hS]
    simp only [← hu, List.mem_ofFn]
  · exact nearIso_of_isRoundedBy hvi (hlink ▸ hP.embedded) (hlink ▸ hL)

/-- Pushing the edge after `u` across a square onto `p` and `q` keeps the class. -/
theorem HasCurveClass.flip (hc : HasCurveClass S next L) (h : ∀ v, next v ∈ S ↔ v ∈ S)
    {u p q : Vertex} (hu : u ∈ S) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
    (hup : Adjacent u p) (hadj : Adjacent p q) (hqu : Adjacent q (next u)) :
    HasCurveClass (insert p (insert q S)) (flipNext S next h u p q) L := by
  obtain ⟨P, hP, hS, hnext, hL⟩ := hc
  obtain ⟨e₁, e₂, e₃, e₄⟩ := flipNext_values h hu hp hq hpq
  obtain ⟨i, hi⟩ := (hS u).1 hu
  obtain ⟨s, t, hst⟩ := List.append_of_mem hi
  have hrot : P i ~r u :: (t ++ s) := hst ▸ List.isRotated_append
  obtain ⟨b, r, hbr⟩ : ∃ b r, t ++ s = b :: r :=
    List.exists_cons_of_ne_nil fun e => by
      have := hrot.perm.length_eq
      rw [e] at this
      have := hP.three_le i
      simp only [List.length_cons, List.length_nil] at *
      omega
  rw [hbr] at hrot
  have hold : ∀ e ∈ (u :: b :: r).zip ((u :: b :: r).rotate 1), next e.1 = e.2 := fun e he =>
    hnext i e ((mem_zip_rotate_of_isRotated hrot).2 he)
  simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.zip_cons_cons,
    List.mem_cons] at hold
  obtain rfl : next u = b := hold _ (Or.inl rfl)
  have hmem : ∀ j v, v ∈ P j → v ∈ S := fun j v hv => (hS v).2 ⟨j, hv⟩
  have hnd := hrot.nodup_iff.1 (hP.nodup i)
  have hpush : IsSquarePush P (Function.update P i (u :: p :: q :: next u :: r)) :=
    ⟨i, u, next u, p, q, r, hrot,
      ⟨hP.adjacent i (u, next u) ((mem_zip_rotate_of_isRotated hrot).2 (by
      simp [List.rotate_cons_succ])), hup, hadj, hqu, fun e => hq (e ▸ hu),
      fun e => hp (e ▸ (h u).2 hu)⟩,
      fun j => ⟨fun e => hp (hmem j _ e), fun e => hq (hmem j _ e)⟩, rfl⟩
  obtain ⟨hP', hiff⟩ := hP.isRoundedBy_iff_of_reflTransGen (.single hpush) (L := L)
  refine ⟨_, hP', fun v => ?_, fun j e he => ?_, hiff.1 hL⟩
  · constructor
    · simp only [Finset.mem_insert]
      rintro (rfl | rfl | hv)
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp⟩
      · obtain ⟨j, hj⟩ := (hS v).1 hv
        rcases eq_or_ne j i with rfl | hji
        · refine ⟨j, ?_⟩
          have := hrot.mem_iff.1 hj
          simp only [List.mem_cons] at this
          simp only [Function.update_self, List.mem_cons]
          tauto
        · exact ⟨j, by simpa [hji] using hj⟩
    · rintro ⟨j, hj⟩
      simp only [Finset.mem_insert]
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self, List.mem_cons] at hj
        rcases hj with rfl | rfl | rfl | rfl | hj
        exacts [.inr (.inr hu), .inl rfl, .inr (.inl rfl), .inr (.inr ((h u).2 hu)),
          .inr (.inr (hmem j v
            (hrot.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))))]
      · exact .inr (.inr (hmem j v (by simpa [hji] using hj)))
  · rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
        List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · exact e₁
      · exact e₂
      · exact e₃
      · have hv : e.1 ∈ next u :: r := (List.of_mem_zip he).1
        rw [e₄ e.1 (hmem j _ (hrot.mem_iff.2 (List.mem_cons_of_mem _ hv)))
          fun e' => (List.nodup_cons.1 hnd).1 (e' ▸ hv)]
        exact hold e (Or.inr he)
    · simp only [Function.update_of_ne hji] at he
      have hv : e.1 ∈ P j := (List.of_mem_zip he).1
      rw [e₄ e.1 (hmem j _ hv) fun e' => hP.disjoint j i hji _ (e' ▸ hv) hi]
      exact hnext j e he

variable {ι : Type*} {sq : ι → Square} {a b : TongueState ι} {t : ι} {u p q : Vertex}

/-- **A push keeps the class.** -/
theorem IsPush.hasCurveClass (h : IsPush sq a t u p q b) (hc : HasCurveClass a.S a.next L) :
    HasCurveClass b.S b.next L := by
  obtain ⟨hS, hmem, hn⟩ := h.curve_eq
  rw [hS, hn]
  have hup : u ≠ p := fun e => h.notMem_fst (e ▸ h.mem)
  have huq : u ≠ q := fun e => h.notMem_snd (e ▸ h.mem)
  have hu' : a.next u ∈ a.S := (hmem u).2 h.mem
  have hp' : a.next u ≠ p := fun e => h.notMem_fst (e ▸ hu')
  have hq' : a.next u ≠ q := fun e => h.notMem_snd (e ▸ hu')
  have key : ∀ x y, edgeChain u (a.next u) x y + edgeChain (a.next u) q x y + edgeChain q p x y +
      edgeChain p u x y ≠ 0 → Adjacent x y := fun x y hne =>
    adjacent_of_boundary_ne_zero (right_ne_zero_of_mul ((h.circle x y).symm ▸ hne))
  refine hc.flip hmem h.mem h.notMem_fst h.notMem_snd h.ne (key p u ?_).symm (key q p ?_).symm
    (key (a.next u) q ?_).symm <;>
    simp [edgeChain, hup, hup.symm, huq, huq.symm, hp', hp'.symm, hq', hq'.symm, h.ne, h.ne.symm]

/-- **A tongue path keeps the class.** -/
theorem IsTonguePath.hasCurveClass {k : List ι} (h : IsTonguePath sq a k b)
    (hc : HasCurveClass a.S a.next L) : HasCurveClass b.S b.next L := by
  induction h with
  | nil => exact hc
  | cons hp _ ih => exact ih (hp.hasCurveClass hc)

end FloerLinks.Detection
