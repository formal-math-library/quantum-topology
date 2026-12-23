import Canon.Lemmas.KLR.StendhalPicture.Realise

/-!
# Stacking drawn Stendhal diagrams

A picture is put on top of another one with the same Stendhal triple at its top: the lower picture
in the lower third of the strip, the upper one in the upper third, and straight segments join the
strands in the middle. The crossings and dots of the stack are those of the lower picture followed
by those of the upper one.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece Neighbours)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- Other names for the black strands. -/
def Strand.rename (σ : Equiv.Perm (Fin (Multiset.card ν))) : Equiv.Perm (Strand l ν) :=
  Equiv.sumCongr (Equiv.refl _) σ

namespace StrandRow

variable (σ : Equiv.Perm (Fin (Multiset.card ν)))

/-- The row with other names for the black strands. -/
def rename (r : StrandRow l ν) : StrandRow l ν := ⟨r.order.trans σ, r.kappa⟩

variable {σ} {i i' : Seq ν} (hi : ∀ a, i'.1 a = i.1 (σ a))

include hi

theorem triple_rename (r : StrandRow l ν) :
    (r.rename σ).triple i = (r.triple i' : StendhalTriple lam ν) := by
  have e : i.1 ∘ (r.rename σ).order = i'.1 ∘ r.order := funext fun j => (hi (r.order j)).symm
  exact congrArg₂ StendhalTriple.mk (Subtype.ext e) rfl

/-- A crossing or dot with other names for the black strands is drawn as the same piece. -/
theorem Draws.rename {r r' : StrandRow l ν} {e : Sym2 (Strand l ν)} {p : Piece lam ν}
    (h : Draws i' r e p r') : Draws i (r.rename σ) (e.map (Strand.rename σ)) p (r'.rename σ) := by
  cases h with
  | dot _ j => rw [← triple_rename hi]; exact Draws.dot (r.rename σ) j
  | cross _ j hn => rw [← triple_rename hi] at hn ⊢; exact Draws.cross (r.rename σ) j hn
  | left _ _ m ho h =>
    have h' : ((r.rename σ).triple i : StendhalTriple lam ν).Step m ((r'.rename σ).triple i) := by
      rwa [triple_rename hi, triple_rename hi]
    have e : (StendhalDiagram.left m ((r.rename σ).triple i) ((r'.rename σ).triple i) :
        Piece lam ν) = StendhalDiagram.left m (r.triple i') (r'.triple i') := by
        rw [triple_rename hi, triple_rename hi]
    exact e ▸ Draws.left (r.rename σ) (r'.rename σ) m (congrArg (Equiv.trans · σ) ho) h'
  | right _ _ m ho h =>
    have h' : ((r'.rename σ).triple i : StendhalTriple lam ν).Step m ((r.rename σ).triple i) := by
      rwa [triple_rename hi, triple_rename hi]
    have e : (StendhalDiagram.right m ((r'.rename σ).triple i) ((r.rename σ).triple i) :
        Piece lam ν) = StendhalDiagram.right m (r'.triple i') (r.triple i') := by
      rw [triple_rename hi, triple_rename hi]
    exact e ▸ Draws.right (r'.rename σ) (r.rename σ) m (congrArg (Equiv.trans · σ) ho) h'

/-- A run with other names for the black strands has the same stack. -/
theorem Run.rename {r r' : StrandRow l ν} {M : List (Sym2 (Strand l ν))} {w : List (Piece lam ν)}
    (h : Run i' r M w r') :
    Run i (r.rename σ) (M.map (Sym2.map (Strand.rename σ))) w (r'.rename σ) := by
  induction h with
  | nil r => exact Run.nil _
  | cons hd _ ih => exact Run.cons (hd.rename hi) ih

end StrandRow

namespace StendhalPicture

section Rename

variable {c : Strand l ν → C(unitInterval, ℝ)} {d : Fin (Multiset.card ν) → Finset unitInterval}
  (τ : Equiv.Perm (Fin l)) (σ : Equiv.Perm (Fin (Multiset.card ν)))

/-- The names of the strands do not matter. -/
theorem IsGeneric.rename (h : IsGeneric c d) :
    IsGeneric (fun s => c (Equiv.sumCongr τ σ s)) fun a => d (σ a) where
  crosses hst _ e := h.crosses ((Equiv.sumCongr τ σ).injective.ne hst) e
  eq_or_eq hst e e' := (h.eq_or_eq ((Equiv.sumCongr τ σ).injective.ne hst) e e').imp
    (fun h => (Equiv.sumCongr τ σ).injective h) fun h => (Equiv.sumCongr τ σ).injective h
  dot_free {a y} hy := by
    obtain ⟨h0, h1, hs⟩ := h.dot_free hy
    exact ⟨h0, h1, fun s hsa => hs _ fun e => hsa ((Equiv.sumCongr τ σ).injective e)⟩

/-- The names of the black strands of a diagram do not matter. -/
theorem IsDiagram.rename (h : IsDiagram c d) :
    IsDiagram (fun s => c (Strand.rename σ s)) fun a => d (σ a) :=
  ⟨h.toIsGeneric.rename (Equiv.refl _) σ, h.red_lt⟩

/-- The crossings and dots with other names for the strands. -/
theorem event_rename {y : unitInterval} {e : Sym2 (Strand l ν)} :
    Event (fun s => c (Equiv.sumCongr τ σ s)) (fun a => d (σ a)) y e ↔
      Event c d y (e.map (Equiv.sumCongr τ σ)) := by
  constructor
  · rintro (⟨s, t, hst, h, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨_, _, (Equiv.sumCongr τ σ).injective.ne hst, h, rfl⟩
    · exact Or.inr ⟨_, ha, rfl⟩
  · rintro (⟨s, t, hst, h, he⟩ | ⟨a, ha, he⟩)
    · refine Or.inl ⟨(Equiv.sumCongr τ σ).symm s, (Equiv.sumCongr τ σ).symm t,
        (Equiv.sumCongr τ σ).symm.injective.ne hst, by simpa using h, ?_⟩
      refine Sym2.map.injective (Equiv.sumCongr τ σ).injective ?_
      rw [he, Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · refine Or.inr ⟨σ.symm a, by simpa using ha, ?_⟩
      refine Sym2.map.injective (Equiv.sumCongr τ σ).injective ?_
      rw [he, Sym2.map_mk]
      simp

/-- Listing the crossings and dots with other names for the strands. -/
theorem Lists.rename {L : List (unitInterval × Sym2 (Strand l ν))} (h : Lists c d L) :
    Lists (fun s => c (Equiv.sumCongr τ σ s)) (fun a => d (σ a))
      (L.map (Prod.map id (Sym2.map (Equiv.sumCongr τ σ).symm))) := by
  have hi : Function.Injective (Prod.map id (Sym2.map (Equiv.sumCongr τ σ).symm) :
      unitInterval × Sym2 (Strand l ν) → _) :=
    Function.injective_id.prodMap (Sym2.map.injective (Equiv.injective _))
  refine ⟨h.1.map hi, List.pairwise_map.2 h.2.1, fun y e => ?_⟩
  have h1 := List.mem_map_of_injective hi (a := (y, e.map (Equiv.sumCongr τ σ))) (l := L)
  rw [event_rename, h.2.2, ← h1, Prod.map_apply, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id,
    id, id]

/-- Listing the crossings and dots of glued curves. -/
theorem Lists.glue {c' : Strand l ν → C(unitInterval, ℝ)}
    {d' : Fin (Multiset.card ν) → Finset unitInterval}
    {L L' : List (unitInterval × Sym2 (Strand l ν))} (h : Lists c d L) (h' : Lists c' d' L')
    (hc : IsGeneric c d) (hc' : IsGeneric c' d') (hj : ∀ s t, c s 1 < c t 1 ↔ c' s 0 < c' t 0) :
    Lists (fun s => StendhalPicture.glue (c s) (c' s)) (glueDots d d')
      (L.map (Prod.map lower id) ++ L'.map (Prod.map upper id)) := by
  have hlt : ∀ p ∈ L.map (Prod.map lower id), ∀ q ∈ L'.map (Prod.map upper id), p.1 < q.1 := by
    intro _ h1 _ h2
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h2
    refine lower_lt_upper p.1 q.1 ?_
    rcases (h'.2.2 q.1 q.2).2 hq with ⟨s, t, hst, e, -⟩ | ⟨a, ha, -⟩
    exacts [(hc'.crosses hst e).1, (hc'.dot_free ha).1]
  refine ⟨List.nodup_append.2 ⟨h.1.map (lower_injective.prodMap Function.injective_id),
    h'.1.map (upper_injective.prodMap Function.injective_id), ?_⟩,
    List.pairwise_append.2 ⟨List.pairwise_map.2 (h.2.1.imp fun {p q} hpq => ?_),
      List.pairwise_map.2 (h'.2.1.imp fun {p q} hpq => ?_), fun p hp q hq => (hlt p hp q hq).le⟩,
    fun y e => ?_⟩
  · rintro p h1 q h2 rfl
    exact lt_irrefl _ (hlt p h1 p h2)
  · exact not_lt.1 fun hlt => hpq.not_gt (lower_lt_lower.1 hlt)
  · have h1 : (p.1 : ℝ) ≤ q.1 := hpq
    show ((p.1 : ℝ) + 2) / 3 ≤ (q.1 + 2) / 3
    linarith
  · rw [hc.event_glue hj, List.mem_append, List.mem_map, List.mem_map]
    simp [h.2.2, h'.2.2, eq_comm, and_comm]

end Rename

variable (P Q : StendhalPicture lam ν)

/-- The black strands are numbered along the bottom. -/
theorem order_row_zero : (P.row 0).order = 1 :=
  Tuple.sort_eq_refl_iff_monotone.2 fun _ _ h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (P.black_lt h).le

variable {P Q} (h : Q.triple 1 = P.triple 0)

include h

/-- Where two pictures fit together, the strands are in the same order. -/
theorem lt_iff_lt_of_triple_eq (s t : Strand l ν) :
    Q.curve s 1 < Q.curve t 1 ↔ P.curve (Strand.rename (Q.row 1).order.symm s) 0 <
      P.curve (Strand.rename (Q.row 1).order.symm t) 0 := by
  have hk : (Q.row 1).kappa = (P.row 0).kappa := congrArg StendhalTriple.kappa h
  have h0 := P.fits_row_zero
  have hf : (Q.row 1).Fits fun s => P.curve (Strand.rename (Q.row 1).order.symm s) 0 := by
    refine ⟨fun i j hij => ?_, fun m j => ?_⟩
    · have := P.black_lt hij
      simpa [Strand.rename] using this
    · rw [hk, h0.lt_kappa_iff, order_row_zero]
      simp [Strand.rename]
  exact Q.fits_row_one.lt_iff_lt hf Q.curve_one_injective
    (P.curve_zero_injective.comp (Strand.rename _).injective) (fun m m' hm => Q.red_lt hm 1)
    (fun m m' hm => P.red_lt hm 0) s t

omit h in
/-- The picture `P` on top of the picture `Q`. -/
noncomputable def stack (P Q : StendhalPicture lam ν) (h : Q.triple 1 = P.triple 0) :
    StendhalPicture lam ν :=
  have hd := Q.isDiagram.glue (P.isDiagram.rename (Q.row 1).order.symm) (lt_iff_lt_of_triple_eq h)
  { label := Q.label
    curve := fun s => glue (Q.curve s) (P.curve (Strand.rename (Q.row 1).order.symm s))
    dots := glueDots Q.dots fun a => P.dots ((Q.row 1).order.symm a)
    red_lt := hd.red_lt
    black_lt := fun {a b} hab => by
      have e : lower 0 = 0 := Subtype.ext (by show (0 : ℝ) / 3 = 0; norm_num)
      rw [← e, glue_lower, glue_lower]; exact Q.black_lt hab
    crosses := hd.crosses
    eq_or_eq := hd.eq_or_eq
    dot_free := hd.dot_free }

/-- The labels of the upper picture are those of the lower one, read at its top. -/
theorem label_eq_of_triple_eq (a : Fin (Multiset.card ν)) :
    P.label.1 a = Q.label.1 ((Q.row 1).order a) := by
  have h1 := congrFun (congrArg (fun s => s.seq.1) h) a
  have h2 : (P.triple 0).seq.1 a = P.label.1 ((P.row 0).order a) := rfl
  rw [order_row_zero] at h2
  exact h2.symm.trans h1.symm

theorem row_zero_stack : (P.stack Q h).row 0 = Q.row 0 := by
  have e : lower 0 = 0 := Subtype.ext (by show (0 : ℝ) / 3 = 0; norm_num)
  refine (P.stack Q h).fits_row_zero.eq (Q.fits_row_zero.congr fun s t => ?_)
  show _ ↔ glue _ _ 0 < glue _ _ 0
  rw [← e, glue_lower, glue_lower, e]

theorem row_one_stack : (P.stack Q h).row 1 = (P.row 1).rename (Q.row 1).order := by
  have e : upper 1 = 1 := Subtype.ext (by show ((1 : ℝ) + 2) / 3 = 1; norm_num)
  have hc : ∀ s, (P.stack Q h).curve s 1 = P.curve (Strand.rename (Q.row 1).order.symm s) 1 :=
    fun s => by
      show glue _ _ 1 = _
      rw [← e, glue_upper, e]
  refine (P.stack Q h).fits_row_one.eq ⟨fun i j hij => ?_, fun m j => ?_⟩
  · have := P.fits_row_one.strictMono hij
    simp only [hc]
    simpa [Strand.rename, StrandRow.rename] using this
  · rw [hc, hc]
    exact (P.fits_row_one.lt_kappa_iff m j).trans (by simp [Strand.rename, StrandRow.rename])

/-- The triple at the bottom of a stack. -/
theorem triple_zero_stack : (P.stack Q h).triple 0 = Q.triple 0 := by
  rw [← triple_row, row_zero_stack h, ← triple_row]
  rfl

/-- The triple at the top of a stack. -/
theorem triple_one_stack : (P.stack Q h).triple 1 = P.triple 1 := by
  rw [← triple_row, row_one_stack h, ← triple_row]
  exact StrandRow.triple_rename (label_eq_of_triple_eq h) _

/-- Reading a stack. -/
theorem weaklyReads_stack {L L' : List (unitInterval × Sym2 (Strand l ν))} (hP : P.WeaklyReads L)
    (hQ : Q.WeaklyReads L') : (P.stack Q h).WeaklyReads (L'.map (Prod.map lower id) ++
      L.map (Prod.map upper (Sym2.map (Strand.rename (Q.row 1).order)))) := by
  have h1 := Lists.glue hQ (Lists.rename (Equiv.refl _) (Q.row 1).order.symm hP)
    Q.isDiagram.toIsGeneric (P.isDiagram.rename _).toIsGeneric (lt_iff_lt_of_triple_eq h)
  rw [List.map_map] at h1
  exact h1

end StendhalPicture

end KLR
