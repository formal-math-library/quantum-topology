import Canon.Lemmas.KLR.WStendhalPicture.Free

/-!
# Reading and drawing `w`-Stendhal diagrams

The crossings and dots of a drawn `w`-Stendhal diagram lead from the row at its bottom to the row at
its top, and every run of crossings and dots in which the red strands draw a reduced diagram of `w`
is read off from a picture.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open WStendhalDiagram (Piece IsReducedFor)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

namespace WStrandRow

variable {e : Fin (Multiset.card (Strand.names l ν)) ≃ Strand l ν}

/-- The row `r` and the row `ρ`, in which the strands numbered by `e` are all black, list the
strands in the same order. -/
def Agrees (e : Fin (Multiset.card (Strand.names l ν)) ≃ Strand l ν) (r : WStrandRow l ν)
    (ρ : StrandRow 0 (Strand.names l ν)) : Prop :=
  ρ.Fits (r.pos ∘ Strand.free e)

variable {r r' : WStrandRow l ν} {ρ ρ' : StrandRow 0 (Strand.names l ν)}

/-- Positions at which the strands stand in both rows. -/
theorem agrees_of_fits {x : Strand l ν → ℝ} (hx : Function.Injective x) (h : r.Fits x)
    (h' : ρ.Fits (x ∘ Strand.free e)) : Agrees e r ρ :=
  h'.congr fun _ _ => h.lt_iff_lt r.fits_pos hx r.pos_injective _ _

/-- Rows that agree have the same standard positions, up to their order. -/
theorem Agrees.lt_iff_lt (h : Agrees e r ρ) (s t : Strand 0 (Strand.names l ν)) :
    r.pos (Strand.free e s) < r.pos (Strand.free e t) ↔ ρ.pos s < ρ.pos t :=
  StrandRow.Fits.lt_iff_lt h ρ.fits_pos (r.pos_injective.comp (Strand.free e).injective)
    ρ.pos_injective (fun m => m.elim0) (fun m => m.elim0) s t

/-- A black crossing or dot is drawn as a piece. -/
theorem Agrees.exists_draws (h : Agrees e r ρ) (i : Seq ν) {j : Seq (Strand.names l ν)}
    {f : Sym2 (Strand 0 (Strand.names l ν))}
    {p : StendhalDiagram.Piece (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν)}
    (hd : StrandRow.Draws j ρ f p ρ') (hf : ∀ m, f.map (Strand.free e) ≠ s(Sum.inl m, Sum.inl m)) :
    ∃ (q : Piece lam ν) (r' : WStrandRow l ν), Draws i r (f.map (Strand.free e)) q r' ∧
      Agrees e r' ρ' := by
  rcases hd.adjacent with ⟨rfl, a, rfl⟩ | ⟨s, t, rfl, ha⟩
  · rw [Sym2.map_mk, Strand.free_inr] at hf ⊢
    rcases ha : e a with m | b
    · exact absurd (by rw [ha]) (hf m)
    · obtain ⟨r, σ⟩ := r
      have hd := Draws.inl (lam := lam) σ (StrandRow.Draws.dot (i := i) r (r.order.symm b))
      rw [Equiv.apply_symm_apply] at hd
      exact ⟨_, _, hd, h⟩
  · have hx : Function.Injective (ρ'.pos ∘ (Strand.free e).symm) :=
      ρ'.pos_injective.comp (Strand.free e).symm.injective
    have h1 : r.Fits (ρ.pos ∘ (Strand.free e).symm) := r.fits_pos.congr fun s t => by
      have := h.lt_iff_lt ((Strand.free e).symm s) ((Strand.free e).symm t)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    have h2 := fits_ofPositions hx
    obtain ⟨q, hq⟩ := h1.exists_draws (lam := lam) h2
      (ρ.pos_injective.comp (Strand.free e).symm.injective) (ha.comp (Strand.free e).symm) i
    refine ⟨q, _, hq, agrees_of_fits hx h2 ?_⟩
    have : (ρ'.pos ∘ (Strand.free e).symm) ∘ Strand.free e = ρ'.pos :=
      funext fun s => congrArg ρ'.pos ((Strand.free e).symm_apply_apply s)
    rw [this]
    exact ρ'.fits_pos

/-- A piece is drawn as a black crossing or dot. -/
theorem Agrees.exists_draws' (h : Agrees e r ρ) {i : Seq ν} (j : Seq (Strand.names l ν))
    {f : Sym2 (Strand l ν)} {q : Piece lam ν} (hd : Draws i r f q r') :
    ∃ (p : StendhalDiagram.Piece (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν)) (ρ' : _),
      StrandRow.Draws j ρ (f.map (Strand.free e).symm) p ρ' ∧ Agrees e r' ρ' := by
  rcases hd.adjacent with ⟨rfl, a, rfl⟩ | ⟨s, t, rfl, ha⟩
  · have hd := StrandRow.Draws.dot (lam := (Fin.elim0 : Fin 0 → Strand l ν → ℕ)) (i := j) ρ
      (ρ.order.symm (e.symm (Sum.inr a)))
    rw [Equiv.apply_symm_apply] at hd
    exact ⟨_, _, hd, h⟩
  · have hx := r'.pos_injective.comp (Strand.free e).injective
    obtain ⟨ρ', h'⟩ : ∃ ρ' : StrandRow 0 (Strand.names l ν), ρ'.Fits (r'.pos ∘ Strand.free e) :=
      ⟨⟨Tuple.sort fun k => (r'.pos ∘ Strand.free e) (Sum.inr k),
        ⟨fun m => m.elim0, fun m => m.elim0⟩⟩, StrandRow.fits_sort hx rfl fun m => m.elim0⟩
    have ha' := ha.comp (Strand.free e)
    obtain ⟨p, hp⟩ := StrandRow.Fits.exists_draws
      (lam := (Fin.elim0 : Fin 0 → Strand l ν → ℕ)) h h'
      (r.pos_injective.comp (Strand.free e).injective) (fun m => m.elim0) ha'.lt_iff_of_ne ha'.lt
      ha'.lt' ha'.lt_iff_lt j
    exact ⟨p, ρ', hp, h'⟩

/-- Only one row agrees with a row of black strands. -/
theorem Agrees.eq (h : Agrees e r ρ) (h' : Agrees e r' ρ) : r = r' :=
  r.fits_pos.eq (r'.fits_pos.congr fun s t => by
    have h1 := h.lt_iff_lt ((Strand.free e).symm s) ((Strand.free e).symm t)
    have h2 := h'.lt_iff_lt ((Strand.free e).symm s) ((Strand.free e).symm t)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1 h2
    exact h2.trans h1.symm)

/-- A run of black crossings and dots is drawn as a stack. -/
theorem Agrees.exists_run (h : Agrees e r ρ) (i : Seq ν) {j : Seq (Strand.names l ν)}
    {M : List (Sym2 (Strand 0 (Strand.names l ν)))}
    {E : List (StendhalDiagram.Piece (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν))}
    (hd : StrandRow.Run j ρ M E ρ')
    (hf : ∀ f ∈ M, ∀ m, f.map (Strand.free e) ≠ s(Sum.inl m, Sum.inl m)) :
    ∃ (E' : List (Piece lam ν)) (r' : WStrandRow l ν),
      Run i r (M.map (Sym2.map (Strand.free e))) E' r' ∧ Agrees e r' ρ' := by
  induction hd generalizing r with
  | nil ρ => exact ⟨[], r, .nil r, h⟩
  | cons hd _ ih =>
    obtain ⟨q, r₁, hq, h₁⟩ := h.exists_draws (lam := lam) i hd (hf _ List.mem_cons_self)
    obtain ⟨E', r', hr, h'⟩ := ih h₁ fun f hf' => hf f (List.mem_cons_of_mem _ hf')
    exact ⟨_, r', .cons hq hr, h'⟩

/-- A stack is drawn as a run of black crossings and dots. -/
theorem Agrees.exists_run' (h : Agrees e r ρ) {i : Seq ν} (j : Seq (Strand.names l ν))
    {M : List (Sym2 (Strand l ν))} {E : List (Piece lam ν)} (hd : Run i r M E r') :
    ∃ (E' : List (StendhalDiagram.Piece (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν)))
      (ρ' : _), StrandRow.Run j ρ (M.map (Sym2.map (Strand.free e).symm)) E' ρ' ∧
        Agrees e r' ρ' := by
  induction hd generalizing ρ with
  | nil r => exact ⟨[], ρ, .nil ρ, h⟩
  | cons hd _ ih =>
    obtain ⟨p, ρ₁, hp, h₁⟩ := h.exists_draws' j hd
    obtain ⟨E', ρ', hr, h'⟩ := ih h₁
    exact ⟨_, ρ', .cons hp hr, h'⟩

end WStrandRow

namespace WStendhalPicture

open WStrandRow (Agrees)

variable {P : WStendhalPicture lam w ν} {L : List (unitInterval × Sym2 (Strand l ν))}

/-- The strands of a picture are in the same order when all of them are read as black strands. -/
theorem agrees_row {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    Agrees P.bottom (P.row y) (P.free.row y) := by
  have hi : Function.Injective fun s => P.curve s y := fun s t h => by
    by_contra hst
    exact P.curve_ne hst hy h
  have hc : (fun s => P.free.curve s y) = (fun s => P.curve s y) ∘ Strand.free P.bottom :=
    funext fun s => by
      rcases s with m | k
      · exact m.elim0
      · rfl
  exact WStrandRow.agrees_of_fits hi (WStrandRow.fits_ofPositions hi)
    (hc ▸ StendhalPicture.fits_row fun _ _ h => P.free.curve_ne h hy)

/-- **Reading a picture.** The crossings and dots of a picture lead from its bottom to its top. -/
theorem WeaklyReads.exists_run (h : P.WeaklyReads L) : ∃ E : List (Piece lam ν),
    WStrandRow.Run P.label (P.row 0) (L.map Prod.snd) E (P.row 1) := by
  obtain ⟨E₀, h₀⟩ := ((weaklyReads_free_iff (F := P.free)
    (Strand.hasEvent_free_iff (fun _ => rfl) fun _ => rfl)).2 h).exists_run
  have hm : ((L.map (Prod.map id (Sym2.map (Strand.free P.bottom).symm))).map Prod.snd).map
      (Sym2.map (Strand.free P.bottom)) = L.map Prod.snd := by
    refine Eq.trans (congrArg _ ?_) (map_map_free_symm P.bottom _)
    rw [List.map_map, List.map_map]
    rfl
  have hf : ∀ f ∈ (L.map (Prod.map id (Sym2.map (Strand.free P.bottom).symm))).map Prod.snd,
      ∀ m, f.map (Strand.free P.bottom) ≠ s(Sum.inl m, Sum.inl m) := fun f hf m hfm => by
    have := List.mem_map_of_mem (f := Sym2.map (Strand.free P.bottom)) hf
    rw [hm, hfm] at this
    obtain ⟨⟨y, f'⟩, hf', rfl : f' = _⟩ := List.mem_map.1 this
    rcases (h.2.2 _ _).2 hf' with ⟨s, t, hst, -, e⟩ | ⟨a, -, e⟩
    · exact hst (by rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
    · simp at e
  obtain ⟨E, r', hE, hr'⟩ :=
    (agrees_row (P := P) (Or.inl rfl)).exists_run (lam := lam) P.label h₀ hf
  rw [hm, hr'.eq (agrees_row (Or.inr rfl))] at hE
  exact ⟨E, hE⟩

/-- No red strand carries a dot. -/
theorem _root_.KLR.WStrandRow.Run.ne_red {i : Seq ν} {r r' : WStrandRow l ν}
    {M : List (Sym2 (Strand l ν))} {E : List (Piece lam ν)} (h : WStrandRow.Run i r M E r')
    {f : Sym2 (Strand l ν)} (hf : f ∈ M) (m : Fin l) : f ≠ s(Sum.inl m, Sum.inl m) := by
  induction h with
  | nil => exact absurd hf List.not_mem_nil
  | cons hd _ ih =>
    rcases List.mem_cons.1 hf with rfl | hf
    · rcases hd.adjacent with ⟨-, a, rfl⟩ | ⟨s, t, rfl, ha⟩
      · simp
      · exact fun e => ha.ne (by rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
    · exact ih hf

/-- An event that occurs at most once has at most one height. -/
theorem eq_of_count_le_one {S : Type*} [DecidableEq S] {L : List (unitInterval × S)} {f : S}
    (h : (L.map Prod.snd).count f ≤ 1) {y y' : unitInterval} (hy : (y, f) ∈ L)
    (hy' : (y', f) ∈ L) : y = y' := by
  induction L with
  | nil => exact absurd hy List.not_mem_nil
  | cons p L ih =>
    rw [List.map_cons, List.count_cons] at h
    have key {z} (hz : (z, f) ∈ L) : 1 ≤ (L.map Prod.snd).count f :=
      List.one_le_count_iff.2 (List.mem_map_of_mem hz)
    rcases List.mem_cons.1 hy with rfl | h1 <;> rcases List.mem_cons.1 hy' with e | h2
    · exact (congrArg Prod.fst e).symm
    · have := key h2
      simp at h; omega
    · subst e
      have := key h1
      simp at h; omega
    · exact ih (by omega) h1 h2

/-- **Every run is drawn**, if its red strands draw a reduced diagram of `w`. -/
theorem exists_weaklyReads_of_run {i : Seq ν} {r r' : WStrandRow l ν}
    {M : List (Sym2 (Strand l ν))} {E : List (Piece lam ν)} (h : WStrandRow.Run i r M E r')
    (ho : r.order = 1) (hr : r.red = w⁻¹) (hr' : r'.red = 1)
    (hM : ∀ m m' : Fin l, M.count s(Sum.inl m, Sum.inl m') ≤ 1) :
    ∃ (P : WStendhalPicture lam w ν) (L : List (unitInterval × Sym2 (Strand l ν))),
      P.label = i ∧ P.row 0 = r ∧ P.row 1 = r' ∧ P.WeaklyReads L ∧ L.map Prod.snd = M := by
  let e := Strand.places r.pos
  let j : Seq (Strand.names l ν) := ⟨e, Multiset.map_univ_val_equiv _⟩
  let ρ : StrandRow 0 (Strand.names l ν) := ⟨1, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩
  have hρ : Agrees e r ρ := ⟨Strand.strictMono_places r.pos_injective, fun m => m.elim0⟩
  obtain ⟨E', ρ', hrun, hρ'⟩ := hρ.exists_run' j h
  obtain ⟨F, L, hj, h0, h1, hL, hLM⟩ := StendhalPicture.exists_reads hrun rfl
  have key {y : unitInterval} (hy : y = 0 ∨ y = 1) {r : WStrandRow l ν} (hr : Agrees e r (F.row y))
      (s t : Strand l ν) : F.curve (Sum.inr (e.symm s)) y < F.curve (Sum.inr (e.symm t)) y ↔
        r.pos s < r.pos t := by
    have h2 := hr.lt_iff_lt ((Strand.free e).symm s) ((Strand.free e).symm t)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    have hi : Function.Injective fun s => F.curve s y := fun s t h => by
      by_contra hst
      exact F.curve_ne hst hy h
    exact (StrandRow.Fits.lt_iff_lt (StendhalPicture.fits_row fun _ _ h => hi.ne h)
      (F.row y).fits_pos hi (F.row y).pos_injective (fun m => m.elim0) (fun m => m.elim0) _ _).trans
        h2.symm
  have k0 := key (Or.inl rfl) (h0 ▸ hρ)
  have k1 := key (Or.inr rfl) (h1 ▸ hρ')
  let P : WStendhalPicture lam w ν :=
    { label := i
      curve := fun s => F.curve (Sum.inr (e.symm s))
      dots := fun b => F.dots (e.symm (Sum.inr b))
      red_lt_top := fun {m m'} hm => (k1 _ _).2 (by
        show r'.toStrandRow.pos (Sum.inl (r'.red.symm m)) <
          r'.toStrandRow.pos (Sum.inl (r'.red.symm m'))
        rw [hr']; exact (r'.pos_red_lt_red _ _).2 hm)
      red_lt_bottom := fun {m m'} hm => (k0 _ _).2 (by
        show r.toStrandRow.pos (Sum.inl (r.red.symm m)) <
          r.toStrandRow.pos (Sum.inl (r.red.symm m'))
        rw [hr]; exact (r.pos_red_lt_red _ _).2 hm)
      red_once := fun {m m'} hm y hy y' hy' => by
        have hne : (Sum.inr (e.symm (Sum.inl m)) : Strand 0 (Strand.names l ν)) ≠
          Sum.inr (e.symm (Sum.inl m')) := by simpa using hm
        have hc := hM m m'
        rw [← List.count_map_of_injective M _ (Sym2.map.injective (Strand.free e).symm.injective),
          ← hLM] at hc
        exact eq_of_count_le_one hc ((hL.2 _ _).1 (Or.inl ⟨_, _, hne, hy, rfl⟩))
          ((hL.2 _ _).1 (Or.inl ⟨_, _, hne, hy', rfl⟩))
      black_lt := fun {a b} hab => (k0 _ _).2 ((r.pos_black_lt_black a b).2 (by rw [ho]; exact hab))
      crosses := fun hst _ hy => F.crosses (by simpa using hst) hy
      eq_or_eq := fun hst hy hy' => (F.eq_or_eq (by simpa using hst) hy hy').imp (by simp) (by simp)
      dot_free := fun {b y} hy => by
        obtain ⟨h0, h1, hs⟩ := F.dot_free hy
        exact ⟨h0, h1, fun s hsb => hs _ (by simpa using hsb)⟩ }
  have hi1 : Function.Injective fun s => P.curve s 1 := fun s t h => by
    by_contra hst
    exact P.curve_ne hst (Or.inr rfl) h
  refine ⟨P, L.map (Prod.map id (Sym2.map (Strand.free e))), rfl,
    (WStrandRow.fits_ofPositions P.curve_zero_injective).eq
      (r.fits_pos.congr fun s t => (k0 s t).symm),
    (WStrandRow.fits_ofPositions hi1).eq (r'.fits_pos.congr fun s t => (k1 s t).symm), ?_, ?_⟩
  · refine (weaklyReads_free_iff (F := F) (e := e)
      (Strand.hasEvent_free_iff (fun k => ?_) fun k => ?_)).1 ?_
    · exact congrArg (fun k => F.curve (Sum.inr k)) (e.symm_apply_apply k).symm
    · rcases he : e k with m | b
      · refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
        have h2 := List.mem_map_of_mem (f := Prod.snd) ((hL.2 y _).1 (Or.inr ⟨k, hy, rfl⟩))
        rw [hLM] at h2
        have h3 := List.mem_map_of_mem (f := Sym2.map (Strand.free e)) h2
        rw [map_map_free_symm, Sym2.map_mk, Strand.free_inr, he] at h3
        exact h.ne_red h3 m rfl
      · exact congrArg F.dots (by rw [← he, Equiv.symm_apply_apply])
    · rw [map_map_free]
      exact hL.weaklyReads
  · rw [← map_map_free_symm e M, ← hLM, List.map_map, List.map_map]
    rfl

end WStendhalPicture

end KLR
