/-
A finite criterion for homomorphisms out of the group of classes.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Generation

/-!
# Homomorphisms out of the classes over points of a circle

A family in a group extends to a homomorphism on the classes as soon as the images of the
generators of each strand commute with their conjugates among themselves and satisfy the relations
that express, by words in the generators of a strand, their conjugates by the generators of the
earlier strands.  These relations exist.

## Main definitions and results

* `LinkHomotopy.HasRelations`.
* `LinkHomotopy.HasRelations.exists_hom`, `LinkHomotopy.hasRelations_gen`.
-/

open Set Function
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ}

/-- A family satisfies the relations of the generators: in the row of each strand a member
commutes with its conjugates by the products of the row, and the conjugate of a member of a row by
an earlier member is given by a word that gives this conjugate for the generators too. -/
structure HasRelations (p : Fin n ↪ openDisc) {Q : Type*} [Group Q] (f : Fin n → Fin n → Q) :
    Prop where
  /-- Members of a row commute with their conjugates. -/
  commute : ∀ m i, i < m → ∀ g ∈ Subgroup.closure (f m '' Iio m), Commute (f m i) (g * f m i * g⁻¹)
  /-- The conjugates of the members of a row by earlier members. -/
  conj : ∀ j k m l, k < j → j < m → l < m → ∃ w : FreeGroup (Fin n),
    w ∈ Subgroup.closure (FreeGroup.of '' Iio m) ∧
      gen p j k * gen p m l * (gen p j k)⁻¹ = FreeGroup.lift (gen p m) w ∧
      f j k * f m l * (f j k)⁻¹ = FreeGroup.lift (f m) w

/-- A homomorphism carries the relations along. -/
theorem HasRelations.map {p : Fin n ↪ openDisc} {Q R : Type*} [Group Q] [Group R]
    {f : Fin n → Fin n → Q} (h : HasRelations p f) (φ : Q →* R) :
    HasRelations p fun j k => φ (f j k) where
  commute m i hi g hg := by
    rw [show (fun k => φ (f m k)) '' Iio m = φ '' (f m '' Iio m) by rw [image_image],
      ← MonoidHom.map_closure] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    simpa using (h.commute m i hi g' hg').map φ
  conj j k m l hk hj hl := by
    obtain ⟨w, hw, e1, e2⟩ := h.conj j k m l hk hj hl
    have hcomp : φ.comp (FreeGroup.lift (f m)) = FreeGroup.lift fun i => φ (f m i) :=
      FreeGroup.ext_hom _ _ fun i => by simp
    exact ⟨w, hw, e1, by rw [← map_inv, ← map_mul, ← map_mul, e2, ← hcomp]; rfl⟩

/-- The word with the last letter deleted. -/
def eraseLast (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

/-- Values on a word in the letters below a bound are those on the word with the last letter
deleted. -/
theorem lift_eraseLast {G : Type*} [Group G] (F : Fin (n + 1) → G) {s : Set (Fin (n + 1))}
    (hs : Fin.last n ∉ s) {w : FreeGroup (Fin (n + 1))}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' s)) :
    FreeGroup.lift F w = FreeGroup.lift (fun i => F i.castSucc) (eraseLast n w) := by
  refine MonoidHom.eqOn_closure (f := FreeGroup.lift F)
    (g := (FreeGroup.lift fun i => F i.castSucc).comp (eraseLast n)) ?_ hw
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun e => hs (e ▸ hi)
  simp [eraseLast]

/-- A homomorphism on a word is the word in the images. -/
theorem map_lift {G H : Type*} [Group G] [Group H] (φ : G →* H) {α : Type*} (F : α → G)
    (w : FreeGroup α) : φ (FreeGroup.lift F w) = FreeGroup.lift (fun i => φ (F i)) w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (φ.comp (FreeGroup.lift F)) _ fun i => by simp) w

/-- Deleting the last letter keeps a word in the letters below a bound below it. -/
theorem eraseLast_mem {m : Fin n} {w : FreeGroup (Fin (n + 1))}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' Iio m.castSucc)) :
    eraseLast n w ∈ Subgroup.closure (FreeGroup.of '' Iio m) := by
  refine (Subgroup.closure_le ((Subgroup.closure (FreeGroup.of '' Iio m)).comap
    (eraseLast n))).2 ?_ hw
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt ((mem_Iio.1 hi).trans (Fin.castSucc_lt_last m)))
  refine Subgroup.subset_closure ⟨i, Fin.castSucc_lt_castSucc_iff.1 hi, ?_⟩
  simp [eraseLast]

/-- The deletion of the last strand fixes the first indices. -/
theorem succAboveEmb_last_apply (i : Fin n) : (Fin.last n).succAboveEmb i = i.castSucc :=
  Fin.succAbove_last_apply i

/-- **The criterion.**  A family with the relations extends to a homomorphism. -/
theorem HasRelations.exists_hom : ∀ {n : ℕ} {p : Fin n ↪ openDisc}, OnCircle p →
    ∀ {Q : Type*} [Group Q] {f : Fin n → Fin n → Q}, HasRelations p f →
      ∃ φ : ConfigClass p →* Q, ∀ j k, k < j → φ (gen p j k) = f j k
  | 0, p, _, _, _, _, _ => ⟨1, fun j => j.elim0⟩
  | n + 1, p, hp, Q, _, f, hf => by
    set p' := (Fin.last n).succAboveEmb.trans p with hp'
    have hsub : HasRelations p' fun j k => f j.castSucc k.castSucc := by
      refine ⟨fun m i hi g hg => hf.commute _ _ (Fin.castSucc_lt_castSucc_iff.2 hi) g ?_,
        fun j k m l hk hj hl => ?_⟩
      · refine Subgroup.closure_mono ?_ hg
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a.castSucc, Fin.castSucc_lt_castSucc_iff.2 ha, rfl⟩
      · obtain ⟨w, hw, e1, e2⟩ := hf.conj j.castSucc k.castSucc m.castSucc l.castSucc
          (Fin.castSucc_lt_castSucc_iff.2 hk) (Fin.castSucc_lt_castSucc_iff.2 hj)
          (Fin.castSucc_lt_castSucc_iff.2 hl)
        have hlast : Fin.last n ∉ Iio m.castSucc := fun h =>
          (Fin.castSucc_lt_last m).not_gt h
        refine ⟨eraseLast n w, eraseLast_mem hw, ?_, ?_⟩
        · have h := congrArg (restrictHom (Fin.last n).succAboveEmb) e1
          have hg : ∀ a b : Fin n, a ≠ b →
              restrictHom (Fin.last n).succAboveEmb (gen p a.castSucc b.castSucc) = gen p' a b :=
            fun a b hab => by
              rw [← succAboveEmb_last_apply, ← succAboveEmb_last_apply, restrictHom_gen hp _ hab]
          rw [map_lift, lift_eraseLast _ hlast hw, map_mul, map_mul, map_inv, hg _ _ hk.ne',
            hg _ _ hl.ne'] at h
          refine h.trans ?_
          refine MonoidHom.eqOn_closure ?_ (eraseLast_mem hw)
          rintro _ ⟨i, hi, rfl⟩
          simp [hg _ _ (ne_of_gt (mem_Iio.1 hi))]
        · rw [← lift_eraseLast _ hlast hw]
          exact e2
    obtain ⟨φ', hφ'⟩ := HasRelations.exists_hom (hp.trans _) hsub
    obtain ⟨Φ, hΦ, hker, hgen⟩ := exists_genHom hp
    set a := f (Fin.last n) with ha
    have hmem : ∀ g : FreeGroup (Fin n), FreeGroup.lift (fun i : Fin n => a i.castSucc) g ∈
        Subgroup.closure (a '' Iio (Fin.last n)) := fun g => by
      have hg : g ∈ Subgroup.closure (range (FreeGroup.of : Fin n → FreeGroup (Fin n))) :=
        FreeGroup.closure_range_of (Fin n) ▸ Subgroup.mem_top g
      refine (Subgroup.closure_le ((Subgroup.closure (a '' Iio (Fin.last n))).comap
        (FreeGroup.lift fun i : Fin n => a i.castSucc))).2 ?_ hg
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
    let ψ : ReducedFreeGroup (Fin n) →* Q := ReducedFreeGroup.lift (fun i : Fin n => a i.castSucc)
      fun i g => hf.commute _ _ (Fin.castSucc_lt_last i) _ (hmem g)
    have hα := hp.isEscapeArc_radialArc (Fin.last n)
    set s := insertHom hα
    set e := retract hα
    have hκ : ∀ x, ∃ v, Φ v = x * (e x)⁻¹ := fun x =>
      (hker _).1 (restrictHom_mul_retract_inv hα x)
    choose κ hκ using hκ
    have hθ : ∀ u : ConfigClass p', ∀ v, ∃ v', Φ v' = s u * Φ v * (s u)⁻¹ := fun u v =>
      (hker _).1 (by rw [map_mul, map_mul, map_inv, (hker _).2 ⟨v, rfl⟩, mul_one, mul_inv_cancel])
    choose θ hθ using hθ
    let G : Subgroup (ConfigClass p') :=
      { carrier := {u | ∀ v, ψ (θ u v) = φ' u * ψ v * (φ' u)⁻¹}
        one_mem' := fun v => by
          rw [show θ 1 v = v from hΦ (by rw [hθ]; simp)]
          simp
        mul_mem' := fun {u u'} hu hu' v => by
          rw [show θ (u * u') v = θ u (θ u' v) from hΦ (by rw [hθ, hθ, hθ, map_mul]; group),
            hu, hu', map_mul]
          group
        inv_mem' := fun {u} hu v => by
          have h := hu (θ u⁻¹ v)
          rw [show θ u (θ u⁻¹ v) = v from hΦ (by rw [hθ, hθ, map_inv]; group)] at h
          rw [map_inv, h]
          group }
    have hG : ∀ u, u ∈ G := fun u => by
      have hu : u ∈ Subgroup.closure (gens p') :=
        closure_gens_eq_top (hp.trans _) ▸ Subgroup.mem_top u
      refine (Subgroup.closure_le G).2 ?_ hu
      rintro _ ⟨j, k, hkj, rfl⟩
      let θ' : ReducedFreeGroup (Fin n) →* ReducedFreeGroup (Fin n) :=
        MonoidHom.mk' (θ (gen p' j k)) fun x y => hΦ (by
          rw [hθ, map_mul, map_mul, hθ, hθ]; group)
      intro v
      refine DFunLike.congr_fun (ReducedFreeGroup.hom_ext (φ := ψ.comp θ')
        (ψ := (MulAut.conj (φ' (gen p' j k))).toMonoidHom.comp ψ) fun l => ?_) v
      show ψ (θ (gen p' j k) _) = φ' (gen p' j k) * _ * (φ' (gen p' j k))⁻¹
      have hψ : ∀ i, ψ (ReducedFreeGroup.mk _ (FreeGroup.of i)) = a i.castSucc := fun i => by
        simp [ψ, ReducedFreeGroup.lift_mk]
      obtain ⟨w, hw, e1, e2⟩ := hf.conj j.castSucc k.castSucc (Fin.last n) l.castSucc
        (Fin.castSucc_lt_castSucc_iff.2 hkj) (Fin.castSucc_lt_last j) (Fin.castSucc_lt_last l)
      have hlast : Fin.last n ∉ Iio (Fin.last n) := lt_irrefl (Fin.last n)
      have hs : s (gen p' j k) = gen p j.castSucc k.castSucc := by
        rw [← succAboveEmb_last_apply, ← succAboveEmb_last_apply]
        exact insertHom_gen hp _ hkj.ne'
      have hv : θ (gen p' j k) (ReducedFreeGroup.mk _ (FreeGroup.of l)) =
          ReducedFreeGroup.mk _ (eraseLast n w) := hΦ <| by
        rw [hθ, hgen, hs, e1, lift_eraseLast _ hlast hw]
        refine DFunLike.congr_fun (FreeGroup.ext_hom _ (Φ.comp (ReducedFreeGroup.mk _))
          fun i => ?_) _
        simp [hgen]
      rw [hv, hψ, hφ' _ _ hkj, e2, lift_eraseLast _ hlast hw, ReducedFreeGroup.lift_mk]
    refine ⟨MonoidHom.mk' (fun x => ψ (κ x) * φ' (restrictHom (Fin.last n).succAboveEmb x))
      fun x y => ?_, fun j k hkj => ?_⟩
    · show ψ (κ (x * y)) * _ = _
      rw [show κ (x * y) = κ x * θ (restrictHom (Fin.last n).succAboveEmb x) (κ y) from hΦ (by
        rw [map_mul, hκ, hκ, hθ, hκ, map_mul]
        show _ = x * (e x)⁻¹ * (e x * _ * (e x)⁻¹)
        group), map_mul, hG _ (κ y), map_mul, map_mul]
      group
    · show ψ (κ (gen p j k)) * φ' _ = _
      induction j using Fin.lastCases with
      | last =>
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hkj.ne
        rw [show κ (gen p (Fin.last n) k.castSucc) =
            ReducedFreeGroup.mk _ (FreeGroup.of k) from hΦ (by
              rw [hκ, hgen, show e _ = 1 from retract_gen_eq_one hp hkj.ne' (Or.inl rfl), inv_one,
                mul_one]), ReducedFreeGroup.lift_mk, FreeGroup.lift_apply_of,
          restrictHom_gen_eq_one hp _ hkj.ne' (Or.inl (notMem_range_succAboveEmb _)), map_one,
          mul_one]
      | cast j =>
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2
          (ne_of_lt (hkj.trans (Fin.castSucc_lt_last j)))
        rw [show κ (gen p j.castSucc k.castSucc) = 1 from hΦ (by
              rw [hκ, show e _ = gen p j.castSucc k.castSucc from retract_gen hp hkj.ne'
                (Fin.castSucc_ne_last j).symm (Fin.castSucc_ne_last k).symm, mul_inv_cancel,
                map_one]), map_one, one_mul, ← succAboveEmb_last_apply, ← succAboveEmb_last_apply,
          restrictHom_gen hp _ (Fin.castSucc_lt_castSucc_iff.1 hkj).ne',
          hφ' _ _ (Fin.castSucc_lt_castSucc_iff.1 hkj)]
        simp

/-- **The generators have the relations.** -/
theorem hasRelations_gen : ∀ {n : ℕ} {p : Fin n ↪ openDisc}, OnCircle p →
    HasRelations p (gen p)
  | 0, p, _ => ⟨fun m => m.elim0, fun j => j.elim0⟩
  | n + 1, p, hp => by
    have ih := hasRelations_gen (hp.trans (Fin.last n).succAboveEmb)
    have hα := hp.isEscapeArc_radialArc (Fin.last n)
    set s := insertHom hα
    have hs : ∀ a b : Fin n, a ≠ b →
        s (gen ((Fin.last n).succAboveEmb.trans p) a b) = gen p a.castSucc b.castSucc :=
      fun a b hab => by
        rw [← succAboveEmb_last_apply, ← succAboveEmb_last_apply]
        exact insertHom_gen hp _ hab
    obtain ⟨Φ, hΦ, hker, hgen⟩ := exists_genHom hp
    have hrow : ∀ w : FreeGroup (Fin n),
        FreeGroup.lift (fun i : Fin n => gen p (Fin.last n) i.castSucc) w =
          Φ (ReducedFreeGroup.mk _ w) := fun w =>
      DFunLike.congr_fun (FreeGroup.ext_hom _ (Φ.comp (ReducedFreeGroup.mk _)) fun i => by
        simp [hgen]) w
    refine ⟨fun m i hi g hg => ?_, fun j k m l hk hj hl => ?_⟩
    · induction m using Fin.lastCases with
      | last =>
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
        obtain ⟨v, rfl⟩ : g ∈ Φ.range := (Subgroup.closure_le Φ.range).2 (by
          rintro _ ⟨a, ha, rfl⟩
          obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (mem_Iio.1 ha))
          exact ⟨_, hgen a⟩) hg
        rw [← hgen, ← map_inv, ← map_mul, ← map_mul]
        exact (ReducedFreeGroup.commute_conj i v).map Φ
      | cast m =>
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
          (ne_of_lt (hi.trans (Fin.castSucc_lt_last m)))
        obtain ⟨g', hg', rfl⟩ : g ∈ (Subgroup.closure
            (gen ((Fin.last n).succAboveEmb.trans p) m '' Iio m)).map s :=
          (Subgroup.closure_le _).2 (by
            rintro _ ⟨a, ha, rfl⟩
            obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2
              (ne_of_lt ((mem_Iio.1 ha).trans (Fin.castSucc_lt_last m)))
            exact ⟨_, Subgroup.subset_closure
              ⟨a, Fin.castSucc_lt_castSucc_iff.1 ha, rfl⟩,
              hs m a (ne_of_gt (Fin.castSucc_lt_castSucc_iff.1 ha))⟩) hg
        have hmi := Fin.castSucc_lt_castSucc_iff.1 hi
        rw [← hs m i hmi.ne', ← map_inv, ← map_mul, ← map_mul]
        exact (ih.commute m i hmi g' hg').map s
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2
        (ne_of_lt (lt_of_lt_of_le hj (Fin.le_last m)))
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2
        (ne_of_lt (hk.trans (lt_of_lt_of_le hj (Fin.le_last m))))
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (lt_of_lt_of_le hl (Fin.le_last m)))
      have hkj := Fin.castSucc_lt_castSucc_iff.1 hk
      have himage : ∀ {t : Set (Fin n)} {u : Set (Fin (n + 1))} {w : FreeGroup (Fin n)},
          (∀ i ∈ t, i.castSucc ∈ u) → w ∈ Subgroup.closure (FreeGroup.of '' t) →
          FreeGroup.map Fin.castSucc w ∈ Subgroup.closure (FreeGroup.of '' u) := by
        intro t u w htu hw
        have : Subgroup.closure (FreeGroup.of '' t) ≤
            (Subgroup.closure (FreeGroup.of '' u)).comap (FreeGroup.map Fin.castSucc) := by
          rw [Subgroup.closure_le]
          rintro _ ⟨i, hi, rfl⟩
          exact Subgroup.subset_closure ⟨i.castSucc, htu i hi, by simp⟩
        exact this hw
      have hmap : ∀ (F : Fin (n + 1) → ConfigClass p) (w : FreeGroup (Fin n)),
          FreeGroup.lift F (FreeGroup.map Fin.castSucc w) =
            FreeGroup.lift (fun i : Fin n => F i.castSucc) w := fun F w =>
        DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift F).comp
          (FreeGroup.map Fin.castSucc)) _ fun i => by simp) w
      induction m using Fin.lastCases with
      | last =>
        obtain ⟨v, hv⟩ := (hker (gen p j.castSucc k.castSucc * gen p (Fin.last n) l.castSucc *
          (gen p j.castSucc k.castSucc)⁻¹)).1 (by
            rw [map_mul, map_mul, restrictHom_gen_eq_one hp _ hl.ne'
              (Or.inl (notMem_range_succAboveEmb _)), mul_one, map_inv, mul_inv_cancel])
        obtain ⟨w, rfl⟩ := ReducedFreeGroup.exists_mk_eq v
        have hw : w ∈ Subgroup.closure (FreeGroup.of '' (univ : Set (Fin n))) := by
          rw [image_univ, FreeGroup.closure_range_of]
          exact Subgroup.mem_top w
        refine ⟨FreeGroup.map Fin.castSucc w,
          himage (fun i _ => Fin.castSucc_lt_last i) hw, ?_, ?_⟩ <;>
          rw [← hv, hmap, hrow]
      | cast m =>
        have hjm := Fin.castSucc_lt_castSucc_iff.1 hj
        have hlm := Fin.castSucc_lt_castSucc_iff.1 hl
        obtain ⟨w, hw, e1, -⟩ := ih.conj j k m l hkj hjm hlm
        have h := congrArg s e1
        rw [map_mul, map_mul, map_inv, hs j k hkj.ne', hs m l hlm.ne', map_lift] at h
        have h' : FreeGroup.lift (fun i => s (gen ((Fin.last n).succAboveEmb.trans p) m i)) w =
            FreeGroup.lift (fun i : Fin n => gen p m.castSucc i.castSucc) w :=
          MonoidHom.eqOn_closure (by
            rintro _ ⟨i, hi, rfl⟩
            simp [hs m i (ne_of_gt (mem_Iio.1 hi))]) hw
        rw [h', ← hmap] at h
        exact ⟨_, himage (fun i hi => Fin.castSucc_lt_castSucc_iff.2 hi) hw, h, h⟩

end LinkHomotopy

end
