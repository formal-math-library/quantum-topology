import Canon.Lemmas.KLR.StendhalPicture.Class
import Canon.Lemmas.KLR.WStendhalPicture.Rows

/-!
# Isotopies of drawn `w`-Stendhal diagrams

All the strands of a `w`-Stendhal diagram may cross each other, like the black strands of a Stendhal
diagram without red strands. Read in this way, with their names as labels, drawn `w`-Stendhal
diagrams are isotopic exactly when they have the same labels, the same order of the strands at the
bottom and, on each strand, the same sequence of crossings and dots.
-/

universe u

open Set

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalPicture (Strip Crosses Takes)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

namespace Strand

/-- The names of all strands. -/
def names (l : ℕ) (ν : Multiset I) : Multiset (Strand l ν) :=
  (Finset.univ : Finset (Strand l ν)).val

/-- The strands at the horizontal positions `x`, from the left. -/
noncomputable def places (x : Strand l ν → ℝ) : Fin (Multiset.card (names l ν)) ≃ Strand l ν :=
  (Tuple.sort (x ∘ (Fintype.equivFin (Strand l ν)).symm)).trans (Fintype.equivFin _).symm

theorem strictMono_places {x : Strand l ν → ℝ} (hx : Function.Injective x) :
    StrictMono fun k => x (places x k) :=
  (Tuple.monotone_sort (x ∘ (Fintype.equivFin (Strand l ν)).symm)).strictMono_of_injective
    (hx.comp (places x).injective)

/-- The order of the strands is determined by their positions. -/
theorem eq_places {x : Strand l ν → ℝ} {e : Fin (Multiset.card (names l ν)) ≃ Strand l ν}
    (he : StrictMono fun k => x (e k)) : e = places x := by
  have hx : Function.Injective x := fun s t hst => by
    have := he.injective (a₁ := e.symm s) (a₂ := e.symm t) (by simpa using hst)
    simpa using this
  have h := Tuple.unique_monotone (f := fun k => x (e k)) (σ := 1) (τ := (places x).trans e.symm)
    he.monotone fun a b hab => by simpa using (strictMono_places hx).monotone hab
  exact Equiv.ext fun k => hx (by simpa using congrFun h k)

/-- The strands numbered by `e`, read as the black strands of a picture without red ones. -/
def free (e : Fin (Multiset.card (names l ν)) ≃ Strand l ν) : Strand 0 (names l ν) ≃ Strand l ν :=
  (Equiv.emptySum (Fin 0) _).trans e

@[simp]
theorem free_inr (e : Fin (Multiset.card (names l ν)) ≃ Strand l ν)
    (k : Fin (Multiset.card (names l ν))) : free e (Sum.inr k) = e k := rfl

@[simp]
theorem free_symm_apply (e : Fin (Multiset.card (names l ν)) ≃ Strand l ν) (s : Strand l ν) :
    (free e).symm s = Sum.inr (e.symm s) := rfl

/-- The crossings and dots of a picture in which all strands are read as black strands. -/
theorem hasEvent_free_iff {c : Strand l ν → C(unitInterval, ℝ)}
    {d : Fin (Multiset.card ν) → Finset unitInterval}
    {F : StendhalPicture (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (names l ν)}
    {e : Fin (Multiset.card (names l ν)) ≃ Strand l ν} (hc : ∀ k, F.curve (Sum.inr k) = c (e k))
    (hd : ∀ k, F.dots k = Sum.elim (fun _ => ∅) d (e k)) {y : unitInterval}
    {f : Sym2 (Strand 0 (names l ν))} :
    F.HasEvent y f ↔ StendhalPicture.Event c d y (f.map (free e)) := by
  have hc' (s) : F.curve s = c (free e s) := by
    rcases s with m | k
    · exact m.elim0
    · exact hc k
  constructor
  · rintro (⟨s, t, hst, h, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨_, _, (free e).injective.ne hst, by rwa [← hc', ← hc'], rfl⟩
    · rw [hd] at hk
      rcases h : e k with m | b
      · rw [h] at hk; exact absurd hk (Finset.notMem_empty _)
      · rw [h] at hk
        exact Or.inr ⟨b, hk, by rw [Sym2.map_mk, free_inr, h]⟩
  · rintro (⟨s, t, hst, h, hf⟩ | ⟨b, hb, hf⟩)
    · refine Or.inl ⟨(free e).symm s, (free e).symm t, (free e).symm.injective.ne hst, ?_, ?_⟩
      · rw [hc', hc', Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
      · refine Sym2.map.injective (free e).injective ?_
        rw [hf, Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · refine Or.inr ⟨e.symm (Sum.inr b), ?_, ?_⟩
      · rw [hd, Equiv.apply_symm_apply]; exact hb
      · refine Sym2.map.injective (free e).injective ?_
        rw [hf, Sym2.map_mk, free_inr, Equiv.apply_symm_apply]

end Strand

namespace WStendhalPicture

variable (P : WStendhalPicture lam w ν)

/-- Different strands do not meet at the bottom and at the top. -/
theorem curve_ne {s t : Strand l ν} (h : s ≠ t) {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    P.curve s y ≠ P.curve t y := fun e => by
  rcases hy with rfl | rfl
  · exact lt_irrefl _ (P.crosses h e).1
  · exact lt_irrefl _ (P.crosses h e).2.1

theorem curve_zero_injective : Function.Injective fun s => P.curve s 0 := fun s t h => by
  by_contra hst
  exact P.curve_ne hst (Or.inl rfl) h

/-- The strands along the bottom, from the left. -/
noncomputable def bottom : Fin (Multiset.card (Strand.names l ν)) ≃ Strand l ν :=
  Strand.places fun s => P.curve s 0

/-- The picture `P`, all its strands read as black strands that are labelled by their names. -/
noncomputable def free :
    StendhalPicture (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν) where
  label := ⟨P.bottom, Multiset.map_univ_val_equiv _⟩
  curve := Sum.elim Fin.elim0 fun k => P.curve (P.bottom k)
  dots k := Sum.elim (fun _ => ∅) P.dots (P.bottom k)
  red_lt {m} := m.elim0
  black_lt h := Strand.strictMono_places P.curve_zero_injective h
  crosses {s t} hst y hy := by
    rcases s with m | a
    · exact m.elim0
    rcases t with m | b
    · exact m.elim0
    exact P.crosses (P.bottom.injective.ne fun e => hst (congrArg _ e)) hy
  eq_or_eq {s t r y} hst h h' := by
    rcases s with m | a
    · exact m.elim0
    rcases t with m | b
    · exact m.elim0
    rcases r with m | c
    · exact m.elim0
    exact (P.eq_or_eq (P.bottom.injective.ne fun e => hst (congrArg _ e)) h h').imp
      (fun e => congrArg _ (P.bottom.injective e)) fun e => congrArg _ (P.bottom.injective e)
  dot_free {k y} hy := by
    obtain ⟨b, hb⟩ : ∃ b, P.bottom k = Sum.inr b := by
      rcases h : P.bottom k with m | b
      · rw [h] at hy; exact absurd hy (Finset.notMem_empty y)
      · exact ⟨b, rfl⟩
    rw [hb] at hy
    obtain ⟨h0, h1, hs⟩ := P.dot_free hy
    refine ⟨h0, h1, fun s hsk => ?_⟩
    rcases s with m | a
    · exact m.elim0
    · exact fun e => hs _ (fun e' => hsk (congrArg _ (P.bottom.injective (e'.trans hb.symm))))
        (e.trans (congrArg (fun s => P.curve s y) hb))

variable {P} {P' : WStendhalPicture lam w ν}

theorem IsImage.takes {φ : Strip ≃ₜ Strip} (h : IsImage φ P P') (s : Strand l ν) :
    Takes φ (P.curve s) (P'.curve s) := h.image_points s

/-- An isotopy keeps the order of the strands at the bottom. -/
theorem Isotopic.bottom_eq (h : P.Isotopic P') : P'.bottom = P.bottom := by
  obtain ⟨φ, hφ, h0, hE, h1⟩ := h
  refine (Strand.eq_places fun a b hab => ?_).symm
  have hst := Strand.strictMono_places P.curve_zero_injective hab
  exact StendhalPicture.lt_of_isotopy hφ h0 (Or.inl rfl) (fun u => let ⟨E, hE⟩ := hE u
    ⟨_, _, hE.takes _, hE.takes _, E.curve_ne (P.bottom.injective.ne hab.ne) (Or.inl rfl)⟩)
    (h1.takes _) (h1.takes _) hst

/-- A homeomorphism that takes a picture to another one does so when the strands are read as black
strands. -/
theorem IsImage.free {φ : Strip ≃ₜ Strip} (h : IsImage φ P P') (hb : P'.bottom = P.bottom) :
    StendhalPicture.IsImage φ P.free P'.free where
  label_eq := Subtype.ext (congrArg DFunLike.coe hb)
  image_points s := by
    rcases s with m | k
    · exact m.elim0
    · exact (h.image_points (P.bottom k)).trans
        (congrArg (fun b : _ ≃ _ => {p : Strip | p.1 = P'.curve (b k) p.2}) hb.symm)
  image_dotPoints k := by
    have key : ∀ s, φ '' {p | p.2 ∈ Sum.elim (fun _ => ∅) P.dots s ∧ p.1 = P.curve s p.2} =
        {p | p.2 ∈ Sum.elim (fun _ => ∅) P'.dots s ∧ p.1 = P'.curve s p.2} := fun s => by
      rcases s with m | b
      · simp
      · exact h.image_dotPoints b
    exact (key (P.bottom k)).trans (congrArg (fun b : _ ≃ _ =>
      {p : Strip | p.2 ∈ Sum.elim (fun _ => ∅) P'.dots (b k) ∧ p.1 = P'.curve (b k) p.2}) hb.symm)

/-- Isotopic pictures are isotopic when the strands are read as black strands. -/
theorem Isotopic.free (h : P.Isotopic P') : P.free.Isotopic P'.free := by
  have hb := h.bottom_eq
  obtain ⟨φ, hφ, h0, hE, h1⟩ := h
  refine ⟨φ, hφ, h0, fun u => ?_, h1.free hb⟩
  obtain ⟨E, hu⟩ := hE u
  refine ⟨E.free, hu.free (Isotopic.bottom_eq ⟨fun t => φ (u * t),
    StendhalPicture.continuous_stop hφ u, ?_, fun t => hE _, ?_⟩)⟩
  · beta_reduce; rw [mul_zero, h0]
  · beta_reduce; rwa [mul_one]

/-- A picture that arises from the strands of `P`, read as black strands, by an isotopy is again a
`w`-Stendhal diagram. -/
noncomputable def ofFree (P : WStendhalPicture lam w ν)
    {F : StendhalPicture (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν)}
    (h : P.free.Isotopic F) : WStendhalPicture lam w ν :=
  have hc (s) : P.free.curve (Sum.inr (P.bottom.symm s)) = P.curve s :=
    congrArg P.curve (P.bottom.apply_symm_apply s)
  have hlt (s t) {y : unitInterval} (hy : y = 0 ∨ y = 1) := h.lt_iff (Sum.inr (P.bottom.symm s))
    (Sum.inr (P.bottom.symm t)) hy
  { label := P.label
    curve := fun s => F.curve (Sum.inr (P.bottom.symm s))
    dots := fun b => F.dots (P.bottom.symm (Sum.inr b))
    red_lt_top := fun hm => (hlt _ _ (Or.inr rfl)).1 (by rw [hc, hc]; exact P.red_lt_top hm)
    red_lt_bottom := fun hm => (hlt _ _ (Or.inl rfl)).1 (by rw [hc, hc]; exact P.red_lt_bottom hm)
    red_once := fun hm => by
      obtain ⟨φ, -, -, -, h1⟩ := h
      refine (h1.takes _).subsingleton (h1.takes _) ?_
      rw [hc, hc]
      exact P.red_once hm
    black_lt := fun hab => (hlt _ _ (Or.inl rfl)).1 (by rw [hc, hc]; exact P.black_lt hab)
    crosses := fun hst _ hy => F.crosses (by simpa using hst) hy
    eq_or_eq := fun hst hy hy' => (F.eq_or_eq (by simpa using hst) hy hy').imp (by simp) (by simp)
    dot_free := fun {b y} hy => by
      obtain ⟨h0, h1, hs⟩ := F.dot_free hy
      exact ⟨h0, h1, fun s hsb => hs _ (by simpa using hsb)⟩ }

/-- Pictures with the same labels are isotopic when they are so with their strands read as black
strands. -/
theorem isotopic_of_free (hl : P'.label = P.label) (h : P.free.Isotopic P'.free) :
    P.Isotopic P' := by
  have hb : P'.bottom = P.bottom := by
    have := h.label_eq
    exact Equiv.ext fun k => congrFun (congrArg Subtype.val this) k
  obtain ⟨φ, hφ, h0, hE, h1⟩ := h
  have key {u : unitInterval} {Q : WStendhalPicture lam w ν}
      {F : StendhalPicture (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν)}
      (hF : StendhalPicture.IsImage (φ u) P.free F) (hl : Q.label = P.label)
      (hc : ∀ s, Q.curve s = F.curve (Sum.inr (P.bottom.symm s)))
      (hd : ∀ b, Q.dots b = F.dots (P.bottom.symm (Sum.inr b))) : IsImage (φ u) P Q := by
    have e (s) : P.free.curve (Sum.inr (P.bottom.symm s)) = P.curve s :=
      congrArg P.curve (P.bottom.apply_symm_apply s)
    have e' (b) : P.free.dots (P.bottom.symm (Sum.inr b)) = P.dots b :=
      congrArg (Sum.elim (fun _ => ∅) P.dots) (P.bottom.apply_symm_apply (Sum.inr b))
    refine ⟨hl, fun s => ?_, fun b => ?_⟩
    · rw [hc, ← e]; exact hF.image_points _
    · rw [hc, hd, ← e, ← e']; exact hF.image_dotPoints _
  refine ⟨φ, hφ, h0, fun u => ?_, key h1 hl (fun s => ?_) fun b => ?_⟩
  · obtain ⟨F, hF⟩ := hE u
    refine ⟨P.ofFree ⟨fun t => φ (u * t), StendhalPicture.continuous_stop hφ u, ?_, fun t => hE _,
      ?_⟩, key hF rfl (fun _ => rfl) fun _ => rfl⟩
    · beta_reduce; rw [mul_zero, h0]
    · beta_reduce; rwa [mul_one]
  · rw [← hb]; exact (congrArg P'.curve (P'.bottom.apply_symm_apply s)).symm
  · rw [← hb]
    exact (congrArg (Sum.elim (fun _ => ∅) P'.dots) (P'.bottom.apply_symm_apply (Sum.inr b))).symm

variable {L L' : List (unitInterval × Sym2 (Strand l ν))}
  {F : StendhalPicture (Fin.elim0 : Fin 0 → Strand l ν → ℕ) (Strand.names l ν)}
  {e : Fin (Multiset.card (Strand.names l ν)) ≃ Strand l ν}

/-- The crossings and dots are read in the same order when all strands are read as black strands. -/
theorem weaklyReads_free_iff (h : ∀ {y f}, F.HasEvent y f ↔
      StendhalPicture.Event P.curve P.dots y (f.map (Strand.free e))) :
    F.WeaklyReads (L.map (Prod.map id (Sym2.map (Strand.free e).symm))) ↔ P.WeaklyReads L := by
  have hi : Function.Injective (Prod.map id (Sym2.map (Strand.free e).symm) :
      unitInterval × Sym2 (Strand l ν) → _) :=
    Function.injective_id.prodMap (Sym2.map.injective (Strand.free e).symm.injective)
  have hf (f : Sym2 (Strand l ν)) : (f.map (Strand.free e).symm).map (Strand.free e) = f := by
    induction f using Sym2.ind with
    | _ s t => rw [Sym2.map_mk, Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hf' (f : Sym2 (Strand 0 (Strand.names l ν))) :
      (f.map (Strand.free e)).map (Strand.free e).symm = f := by
    induction f using Sym2.ind with
    | _ s t => rw [Sym2.map_mk, Sym2.map_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine and_congr (List.nodup_map_iff hi) (and_congr List.pairwise_map ⟨fun H y f => ?_,
    fun H y f => ?_⟩)
  · have := H y (f.map (Strand.free e).symm)
    rw [h, hf] at this
    exact this.trans (List.mem_map_of_injective hi (a := (y, f)))
  · rw [h, H]
    have := List.mem_map_of_injective hi (a := (y, f.map (Strand.free e))) (l := L)
    rw [← this]
    simp [hf']

theorem map_map_free_symm (e : Fin (Multiset.card (Strand.names l ν)) ≃ Strand l ν)
    (M : List (Sym2 (Strand l ν))) :
    (M.map (Sym2.map (Strand.free e).symm)).map (Sym2.map (Strand.free e)) = M := by
  rw [List.map_map, ← Sym2.map_comp, Equiv.self_comp_symm, Sym2.map_id, List.map_id]

theorem map_map_free (e : Fin (Multiset.card (Strand.names l ν)) ≃ Strand l ν)
    (L : List (unitInterval × Sym2 (Strand 0 (Strand.names l ν)))) :
    (L.map (Prod.map id (Sym2.map (Strand.free e)))).map
      (Prod.map id (Sym2.map (Strand.free e).symm)) = L := by
  rw [List.map_map, Prod.map_comp_map, ← Sym2.map_comp, Equiv.symm_comp_self, Sym2.map_id,
    Function.id_comp, Prod.map_id, List.map_id]

variable (P) in
/-- The crossings and dots of a picture can be listed from the bottom to the top. -/
theorem exists_weaklyReads : ∃ L, P.WeaklyReads L := by
  obtain ⟨L, hL⟩ := P.free.exists_weaklyReads
  refine ⟨L.map (Prod.map id (Sym2.map (Strand.free P.bottom))),
    (weaklyReads_free_iff (F := P.free) (Strand.hasEvent_free_iff (fun _ => rfl) fun _ => rfl)).1
      ?_⟩
  rwa [map_map_free]

/-- The events on a strand, when all strands are read as black strands. -/
theorem filter_free (M : List (Sym2 (Strand l ν))) (s : Strand 0 (Strand.names l ν)) :
    (M.map (Sym2.map (Strand.free e).symm)).filter (fun f => decide (s ∈ f)) =
      (M.filter fun f => decide (Strand.free e s ∈ f)).map (Sym2.map (Strand.free e).symm) := by
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun f _ => decide_eq_decide.2 ?_)
  induction f using Sym2.ind with
  | _ u v =>
    show s ∈ s((Strand.free e).symm u, (Strand.free e).symm v) ↔ Strand.free e s ∈ s(u, v)
    rw [Sym2.mem_iff, Sym2.mem_iff, Equiv.eq_symm_apply, Equiv.eq_symm_apply]

/-- The order of the strands at the bottom is that of their numbers. -/
theorem curve_zero_lt_iff (s t : Strand l ν) :
    P.curve s 0 < P.curve t 0 ↔ P.bottom.symm s < P.bottom.symm t := by
  have := (Strand.strictMono_places P.curve_zero_injective).lt_iff_lt (a := P.bottom.symm s)
    (b := P.bottom.symm t)
  rw [← this]
  exact iff_of_eq (congrArg₂ (fun s t => P.curve s 0 < P.curve t 0)
    (P.bottom.apply_symm_apply s).symm (P.bottom.apply_symm_apply t).symm)

theorem bottom_eq_iff : P'.bottom = P.bottom ↔ P'.row 0 = P.row 0 := by
  have hf (P : WStendhalPicture lam w ν) : (P.row 0).Fits fun s => P.curve s 0 :=
    WStrandRow.fits_ofPositions P.curve_zero_injective
  constructor
  · intro h
    exact (hf P').eq ((hf P).congr fun s t => by rw [curve_zero_lt_iff, curve_zero_lt_iff, h])
  · intro h
    refine (Strand.eq_places fun a b hab => ?_).symm
    have := Strand.strictMono_places P.curve_zero_injective hab
    exact ((hf P).lt_iff_lt (h ▸ hf P') P.curve_zero_injective P'.curve_zero_injective _ _).1 this

/-- **Pictures are isotopic exactly when they have the same bottom and, on every strand, the same
crossings and dots in the same order.** -/
theorem WeaklyReads.isotopic_iff (h : P.WeaklyReads L) (h' : P'.WeaklyReads L') :
    P.Isotopic P' ↔ P'.label = P.label ∧ P'.row 0 = P.row 0 ∧ ∀ s : Strand l ν,
      (L.map Prod.snd).filter (fun e => decide (s ∈ e)) =
        (L'.map Prod.snd).filter (fun e => decide (s ∈ e)) := by
  have hL := (weaklyReads_free_iff (F := P.free)
    (Strand.hasEvent_free_iff (fun _ => rfl) fun _ => rfl)).2 h
  have hL' := (weaklyReads_free_iff (F := P'.free)
    (Strand.hasEvent_free_iff (fun _ => rfl) fun _ => rfl)).2 h'
  have hm (e : Fin (Multiset.card (Strand.names l ν)) ≃ Strand l ν)
      (L : List (unitInterval × Sym2 (Strand l ν))) :
      (L.map (Prod.map id (Sym2.map (Strand.free e).symm))).map Prod.snd =
        (L.map Prod.snd).map (Sym2.map (Strand.free e).symm) := by
    rw [List.map_map, List.map_map]; rfl
  constructor
  · intro hP
    have hb := hP.bottom_eq
    refine ⟨let ⟨_, _, _, _, h1⟩ := hP; h1.label_eq, bottom_eq_iff.1 hb, fun s => ?_⟩
    have := hP.free.filter_eq' hL hL' ((Strand.free P.bottom).symm s)
    rw [hm, hm, hb, filter_free, filter_free, Equiv.apply_symm_apply] at this
    exact List.map_injective_iff.2 (Sym2.map.injective (Strand.free P.bottom).symm.injective) this
  · rintro ⟨hl, hr, hs⟩
    have hb := bottom_eq_iff.2 hr
    refine isotopic_of_free hl (StendhalPicture.isotopic_of_swaps
      (StrandRow.swaps_of_filter_eq fun s => ?_) hL hL' rfl rfl ?_ ?_)
    · rw [hm, hm, hb, filter_free, filter_free, hs]
    · exact Subtype.ext (congrArg DFunLike.coe hb)
    · exact StrandRow.ext (by rw [StendhalPicture.order_row_zero, StendhalPicture.order_row_zero])
        (OrderHom.ext _ _ (funext fun m => m.elim0))

end WStendhalPicture

end KLR
