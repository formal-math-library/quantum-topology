/-
The equations of a chain map between the two sides of a third move.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdMatrix

/-!
# Chain maps of third moves that are zero without thick edges

Two maps of a third move differ by a chain map that is zero between the resolutions without thick
edges and filtered by the degree at the crossing passed.  Its entries are maps of degree zero in the
disc, of which there are few: between equal webs they are integers, and between most others they are
zero.  Given these facts, the equations of a chain map leave nothing but the entry between the
resolutions with three thick edges.

As the entries are the same pieces in the disc whatever lies outside, the facts speak of a family of
such maps.

* `KhovanovStudies.LasagnaBraid.SplitMatch.HasFewEntries`: the facts on the entries.
* `KhovanovStudies.LasagnaBraid.SplitMatch.HasFewEntries.eq_zero`: **the other entries vanish**.

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

namespace SplitCube

variable {R : Type} [CommRing R] {S : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] (K : SplitCube R S) {M : Type} [AddCommGroup M] [Module R M]
  {f : S .ac →ₗ[R] M}

/-- The section and the step up at `c` span the middle corner. -/
theorem eq_zero_of_up (h : ∀ p, f (K.sec p) = 0)
    (h' : ∀ p, f (K.up (show IsDrop 2 .ac .a by decide) p) = 0) : f = 0 :=
  LinearMap.ext fun v => by rw [← K.middle_eq v, map_add, h, h', add_zero, LinearMap.zero_apply]

/-- The section and the step up at `a` span it as well. -/
theorem eq_zero_of_up_last (h : ∀ p, f (K.sec p) = 0)
    (h' : ∀ p, f (K.up (show IsDrop 0 .ac .c by decide) p) = 0) : f = 0 := by
  refine K.eq_zero_of_up h fun p => ?_
  have e := K.middle_eq (K.up (show IsDrop 2 .ac .a by decide) p -
    K.up (show IsDrop 0 .ac .c by decide) (K.turn p))
  have e' : K.ret (K.up (show IsDrop 2 .ac .a by decide) p -
      K.up (show IsDrop 0 .ac .c by decide) (K.turn p)) = 0 := by simp [K.ret_up]
  rw [e', map_zero, add_zero] at e
  have k := congrArg f e
  rwa [h, map_sub, h', sub_zero, eq_comm] at k

end SplitCube

attribute [local simp] crossMap_single crossMap_apply TwoWayCube.switchedDiff_apply
  TwoWayCube.sum_corners TwoWayCube.edge_zero_down TwoWayCube.edge_one_down
  TwoWayCube.edge_two_down TwoWayCube.edge_zero_up TwoWayCube.edge_one_up TwoWayCube.edge_two_up

namespace SplitMatch

variable {ι R : Type} [CommRing R] {S S' : ι → BraidCorner → Type} [∀ i x, AddCommGroup (S i x)]
  [∀ i x, Module R (S i x)] [∀ i x, AddCommGroup (S' i x)] [∀ i x, Module R (S' i x)]
  {K : ∀ i, SplitCube R (S i)} {L : ∀ i, SplitCube R (S' i)} (m : ∀ i, SplitMatch (K i) (L i))
  (d : ∀ i x y, S i x →ₗ[R] S' i y)

/-- **There are few maps of degree zero in the disc**, and the entries are such maps, whatever lies
outside: between equal webs they are integers, which do not depend on what lies outside, between
most others they are zero, and at a digon they do not see the small part. -/
structure HasFewEntries : Prop where
  /-- Between equal webs with one thick edge, at the first crossing before. -/
  a_b : ∃ z : ℤ, ∀ i, d i .a .b = z • ((m i).c.toLinearMap ∘ₗ (K i).turn)
  /-- Between equal webs with one thick edge, at the middle crossing before. -/
  b_c : ∃ z : ℤ, ∀ i, d i .b .c = z • (m i).b.toLinearMap
  /-- Between equal webs with two thick edges, at the first crossings before. -/
  ab_bc : ∃ z : ℤ, ∀ i, d i .ab .bc = z • (m i).ab.toLinearMap
  /-- Between equal webs with two thick edges, at the last crossings before. -/
  bc_ab : ∃ z : ℤ, ∀ i, d i .bc .ab = z • (m i).bc.toLinearMap
  /-- Between different webs. -/
  of_ne : ∀ i x y, (x, y) ∈ [(.a, .c), (.b, .b), (.ab, .ab), (.bc, .bc), (.none, .ab),
    (.bc, .none), (.a, .abc), (.abc, BraidCorner.c)] → d i x y = 0
  /-- Out of a digon, by the section. -/
  sec : ∀ i y p, d i .ac y ((K i).sec p) = 0
  /-- Into a digon, by the retraction. -/
  ret : ∀ i x p, (L i).ret (d i x .ac p) = 0
  /-- Out of a digon, to webs with two thick edges. -/
  out : (∀ i p, (L i).down (show IsDrop 0 .ab .b by decide) (d i .ac .ab p) =
    (L i).down (show IsDrop 2 .bc .b by decide) (d i .ac .bc p)) →
      ∀ i, d i .ac .ab = 0 ∧ d i .ac .bc = 0
  /-- Into a digon, from webs with two thick edges. -/
  into : (∀ i p, d i .ab .ac ((K i).up (show IsDrop 0 .ab .b by decide) p) =
    d i .bc .ac ((K i).up (show IsDrop 2 .bc .b by decide) p)) →
      ∀ i, d i .ab .ac = 0 ∧ d i .bc .ac = 0
  /-- From three thick edges to one, the middle one before. -/
  top : (∀ i p, d i .abc .b ((K i).up (show IsDrop 1 .abc .ac by decide) ((K i).sec p)) = 0) →
    ∀ i, d i .abc .b = 0
  /-- From one thick edge to three. -/
  toTop : (∀ i p, (L i).ret ((L i).down (show IsDrop 1 .abc .ac by decide) (d i .b .abc p)) = 0) →
    ∀ i, d i .b .abc = 0

variable {m d} (h : HasFewEntries m d)
  (hdown : ∀ {j x y} (h : IsDrop j x y) (z : ℤ), (∀ i p, z • (K i).down h p = 0) → z = 0)
  (hup : ∀ {j x y} (h : IsDrop j x y) (z : ℤ), (∀ i p, z • (K i).up h p = 0) → z = 0)
  (h0 : ∀ i, d i .none .none = 0)

namespace HasFewEntries

include h

/-- There is nothing between the first crossing before and the last after. -/
theorem ac_eq_zero (i : ι) : d i .a .c = 0 :=
  h.of_ne i _ _ (by simp)

/-- There is nothing between the middle crossings. -/
theorem bb_eq_zero (i : ι) : d i .b .b = 0 :=
  h.of_ne i _ _ (by simp)

include h0

include hdown in
/-- With steps down there is nothing between the resolutions that smooth the crossing passed. -/
theorem thin_down {s : Bool}
    (hd : ∀ i v, crossMap (d i) ((K i).switchedDiff ![false, false, s] v) =
      (L i).switchedDiff ![s, false, false] (crossMap (d i) v))
    (hs : ∀ i x y, x.mask 2 = (if s then 1 else 0) → y.mask 0 = (if s then 0 else 1) →
      d i x y = 0) :
    (∀ i, d i .a .b = 0) ∧ (∀ i, d i .b .c = 0) ∧ ∀ i, d i .ab .bc = 0 := by
  have ea : ∀ i, d i .a .b = 0 := by
    obtain ⟨z, hz⟩ := h.a_b
    obtain rfl := hdown (show IsDrop 0 .a .none by decide) z fun i p => (m i).none.injective <| by
      have e := congrFun (hd i (Pi.single .a p)) .none
      cases s
      · simpa [h0, h.ac_eq_zero, hs i .a .a rfl rfl, hz, (m i).c_down, (K i).down_turn] using e.symm
      · simpa [h0, h.ac_eq_zero, hs i .ac .none rfl rfl, hz, (m i).c_down, (K i).down_turn]
          using e.symm
    exact fun i => (hz i).trans (zero_smul _ _)
  have eb : ∀ i, d i .b .c = 0 := by
    obtain ⟨z, hz⟩ := h.b_c
    obtain rfl := hdown (show IsDrop 1 .b .none by decide) z fun i p => (m i).none.injective <| by
      have e := congrFun (hd i (Pi.single .b p)) .none
      cases s
      · simpa [h0, h.bb_eq_zero, hs i .b .a rfl rfl, hz, (m i).b_down] using e.symm
      · simpa [h0, h.bb_eq_zero, hs i .bc .none rfl rfl, hz, (m i).b_down] using e.symm
    exact fun i => (hz i).trans (zero_smul _ _)
  refine ⟨ea, eb, ?_⟩
  obtain ⟨z, hz⟩ := h.ab_bc
  obtain rfl := hdown (show IsDrop 0 .ab .b by decide) z fun i p => (m i).b.injective <| by
    have e := congrFun (hd i (Pi.single .ab p)) .c
    cases s
    · simpa [eb, h.ac_eq_zero, hs i .ab .ac rfl rfl, hz, (m i).ab_down_mid] using e.symm
    · simpa [eb, h.ac_eq_zero, hs i .abc .c rfl rfl, hz, (m i).ab_down_mid] using e.symm
  exact fun i => (hz i).trans (zero_smul _ _)

include hup in
/-- With steps up there is nothing between the resolutions that smooth the crossing passed. -/
theorem thin_up {s : Bool}
    (hd : ∀ i v, crossMap (d i) ((K i).switchedDiff ![true, true, s] v) =
      (L i).switchedDiff ![s, true, true] (crossMap (d i) v))
    (hs : ∀ i x y, x.mask 2 = (if s then 1 else 0) → y.mask 0 = (if s then 0 else 1) →
      d i x y = 0) :
    (∀ i, d i .a .b = 0) ∧ (∀ i, d i .b .c = 0) ∧ ∀ i, d i .ab .bc = 0 := by
  have ea : ∀ i, d i .a .b = 0 := by
    obtain ⟨z, hz⟩ := h.a_b
    obtain rfl := hup (show IsDrop 0 .a .none by decide) z fun i p => by
      have e := congrFun (hd i (Pi.single .none p)) .b
      have k : (K i).turn (z • (K i).up (show IsDrop 0 .a .none by decide) p) = 0 := by
        refine (m i).c.injective ?_
        cases s
        · simpa [h0, h.bb_eq_zero, hs i .none .ab rfl rfl, hz] using e
        · simpa [h0, h.bb_eq_zero, hs i .c .b rfl rfl, hz] using e
      rw [← (K i).turnBack_turn_apply (z • _), k, map_zero]
    exact fun i => (hz i).trans (zero_smul _ _)
  have eb : ∀ i, d i .b .c = 0 := by
    obtain ⟨z, hz⟩ := h.b_c
    obtain rfl := hup (show IsDrop 1 .b .none by decide) z fun i p => (m i).b.injective <| by
      have e := congrFun (hd i (Pi.single .none p)) .c
      cases s
      · simpa [h0, h.ac_eq_zero, hs i .none .ac rfl rfl, hz] using e
      · simpa [h0, h.ac_eq_zero, hs i .c .c rfl rfl, hz] using e
    exact fun i => (hz i).trans (zero_smul _ _)
  refine ⟨ea, eb, ?_⟩
  obtain ⟨z, hz⟩ := h.ab_bc
  obtain rfl := hup (show IsDrop 1 .ab .a by decide) z fun i p => (m i).ab.injective <| by
    have e := congrFun (hd i (Pi.single .a p)) .bc
    cases s
    · simpa [ea, h.ac_eq_zero, hs i .a .abc rfl rfl, hz] using e
    · simpa [ea, h.ac_eq_zero, hs i .ac .bc rfl rfl, hz] using e
  exact fun i => (hz i).trans (zero_smul _ _)

omit h0 in
/-- Nothing goes to the small part of the digon. -/
theorem ret_crossMap (i : ι) (v : ∀ x, S i x) : (L i).ret (crossMap (d i) v .ac) = 0 := by
  rw [crossMap_apply, map_sum]
  exact Finset.sum_eq_zero fun x _ => h.ret i _ _

include hdown in
/-- The case of steps down at all crossings. -/
theorem eq_zero_down_down
    (hd : ∀ i v, crossMap (d i) ((K i).switchedDiff ![false, false, false] v) =
      (L i).switchedDiff ![false, false, false] (crossMap (d i) v))
    (hs : ∀ i x y, x.mask 2 = 0 → y.mask 0 = 1 → d i x y = 0)
    (hdeg : ∀ i x y, switchedHeight ![false, false, false] x ≠
      switchedHeight ![false, false, false] y → d i x y = 0)
    (i : ι) {x y : BraidCorner} (hxy : ¬(x = .abc ∧ y = .abc)) : d i x y = 0 := by
  obtain ⟨ea, eb, eab⟩ := h.thin_down hdown h0 hd hs
  have hc : ∀ i y, y = .a ∨ y = .b ∨ y = .c → d i .c y = 0 := fun i y hy =>
      LinearMap.ext fun p => by
    rw [← (K i).turn_turnBack_apply p]
    rcases hy with rfl | rfl | rfl
    · have e := congrFun (hd i (Pi.single .ac ((K i).sec ((K i).turnBack p)))) .a
      simpa [h.sec, hs i .a .a rfl rfl] using e
    · have e := congrFun (hd i (Pi.single .ac ((K i).sec ((K i).turnBack p)))) .b
      simpa [h.sec, ea] using e
    · have e := congrFun (hd i (Pi.single .ac ((K i).sec ((K i).turnBack p)))) .c
      simpa [h.sec, h.ac_eq_zero] using e
  have eca i := hc i .a (by simp)
  have ecb i := hc i .b (by simp)
  have ebcbc i : d i .bc .bc = 0 := h.of_ne i _ _ (by simp)
  have ebcab : ∀ i, d i .bc .ab = 0 := by
    obtain ⟨z, hz⟩ := h.bc_ab
    obtain rfl := hdown (show IsDrop 1 .bc .c by decide) z fun i p => (m i).c.injective <| by
      have e := congrFun (hd i (Pi.single .bc p)) .b
      simpa [h.bb_eq_zero, ecb, ebcbc, hz, (m i).bc_down_fst] using e.symm
    exact fun i => (hz i).trans (zero_smul _ _)
  obtain ⟨eacab, eacbc⟩ := h.out (fun i p => by
    have e := congrFun (hd i (Pi.single .ac p)) .b
    exact add_neg_eq_zero.1 (by simpa [ea, ecb] using e.symm)) i
  have ebcac : d i .bc .ac = 0 := LinearMap.ext fun p => by
    have e := congrFun (hd i (Pi.single .bc p)) .a
    exact (L i).eq_zero _ (by simpa [ebcab, eca, hs i .b .a rfl rfl] using e.symm) (h.ret i _ _)
  have eacac : d i .ac .ac = 0 := LinearMap.ext fun p => by
    have e := congrFun (hd i (Pi.single .ac p)) .a
    exact (L i).eq_zero _ (by simpa [eacab, eca, hs i .a .a rfl rfl] using e.symm) (h.ret i _ _)
  cases x <;> cases y <;> first
    | assumption | exact hs i _ _ rfl rfl | exact absurd ⟨rfl, rfl⟩ hxy
    | exact hdeg i _ _ (by decide) | exact hc i _ (by simp)
    | exact h0 i | exact ea i | exact eb i | exact eab i | exact ebcbc i | exact ebcab i
    | exact h.bb_eq_zero i | exact h.ac_eq_zero i

include hup in
/-- The case of steps up at all crossings. -/
theorem eq_zero_up_up
    (hd : ∀ i v, crossMap (d i) ((K i).switchedDiff ![true, true, true] v) =
      (L i).switchedDiff ![true, true, true] (crossMap (d i) v))
    (hs : ∀ i x y, x.mask 2 = 1 → y.mask 0 = 0 → d i x y = 0)
    (hdeg : ∀ i x y, switchedHeight ![true, true, true] x ≠
      switchedHeight ![true, true, true] y → d i x y = 0)
    (i : ι) {x y : BraidCorner} (hxy : ¬(x = .abc ∧ y = .abc)) : d i x y = 0 := by
  obtain ⟨ea, eb, eab⟩ := h.thin_up hup h0 hd hs
  have ha : ∀ i x, d i x .b = 0 → d i x .c = 0 → d i x .a = 0 := fun i x hb hc =>
      LinearMap.ext fun p => by
    have e := h.ret_crossMap i ((K i).switchedDiff ![true, true, true] (Pi.single x p))
    rw [hd] at e
    simpa [-crossMap_apply, hc, (L i).ret_up] using e
  have eba i := ha i _ (h.bb_eq_zero i) (eb i)
  have eabab i : d i .ab .ab = 0 := h.of_ne i _ _ (by simp)
  have ebcab : ∀ i, d i .bc .ab = 0 := by
    obtain ⟨z, hz⟩ := h.bc_ab
    obtain rfl := hup (show IsDrop 2 .bc .b by decide) z fun i p => (m i).bc.injective <| by
      have e := congrFun (hd i (Pi.single .b p)) .ab
      simpa [h.bb_eq_zero, eba, eabab, hz] using e
    exact fun i => (hz i).trans (zero_smul _ _)
  obtain ⟨eabac, ebcac⟩ := h.into (fun i p => by
    have e := congrFun (hd i (Pi.single .b p)) .ac
    simpa [eb, eba, add_neg_eq_zero] using e) i
  have eaa := ha i _ (ea i) (h.ac_eq_zero i)
  have eca := ha i .c (hs i _ _ rfl rfl) (hs i _ _ rfl rfl)
  have eacab : d i .ac .ab = 0 := (K i).eq_zero_of_up (h.sec i _) fun p => by
    have e := congrFun (hd i (Pi.single .a p)) .ab
    simpa [ea, eaa, eabab] using e
  have eacac : d i .ac .ac = 0 := (K i).eq_zero_of_up (h.sec i _) fun p => by
    have e := congrFun (hd i (Pi.single .a p)) .ac
    simpa [eaa, h.ac_eq_zero, eabac] using e
  cases x <;> cases y <;> first
    | assumption | exact hs i _ _ rfl rfl | exact absurd ⟨rfl, rfl⟩ hxy
    | exact hdeg i _ _ (by decide)
    | exact h0 i | exact ea i | exact eb i | exact eab i | exact eba i | exact eabab i
    | exact ebcab i | exact h.bb_eq_zero i | exact h.ac_eq_zero i

include hdown hup in
/-- The case of steps down at the crossing passed and up at the others. -/
theorem eq_zero_up_down
    (hd : ∀ i v, crossMap (d i) ((K i).switchedDiff ![true, true, false] v) =
      (L i).switchedDiff ![false, true, true] (crossMap (d i) v))
    (hs : ∀ i x y, x.mask 2 = 0 → y.mask 0 = 1 → d i x y = 0)
    (hdeg : ∀ i x y, switchedHeight ![true, true, false] x ≠
      switchedHeight ![false, true, true] y → d i x y = 0)
    (i : ι) {x y : BraidCorner} (hxy : ¬(x = .abc ∧ y = .abc)) : d i x y = 0 := by
  obtain ⟨ea, eb, eab⟩ := h.thin_up hup h0 hd hs
  have eabcb := h.top fun i p => by
    have e := congrFun (hd i (Pi.single .ac ((K i).sec p))) .b
    simpa [h.sec, ea] using e
  have ebc0 i : d i .bc .none = 0 := h.of_ne i _ _ (by simp)
  have ebcab : ∀ i, d i .bc .ab = 0 := by
    obtain ⟨z, hz⟩ := h.bc_ab
    obtain rfl := hdown (show IsDrop 1 .bc .c by decide) z fun i p => (m i).c.injective <| by
      have e := congrFun (hd i (Pi.single .bc p)) .b
      simpa [h.bb_eq_zero, eabcb, ebc0, hz, (m i).bc_down_fst] using e.symm
    exact fun i => (hz i).trans (zero_smul _ _)
  have eca : d i .c .a = 0 := LinearMap.ext fun p => by
    have e := h.ret_crossMap i ((K i).switchedDiff ![true, true, false] (Pi.single .c p))
    rw [hd] at e
    simpa [-crossMap_apply, (L i).ret_up] using e
  have eabcc : d i .abc .c = 0 := h.of_ne i _ _ (by simp)
  have eac0 : d i .ac .none = 0 := (K i).eq_zero_of_up_last (h.sec i _) fun p => by
    have e := congrFun (hd i (Pi.single .c p)) .none
    simpa [h0, eca, ebc0] using e
  have eacac : d i .ac .ac = 0 := LinearMap.ext fun p => by
    have e := congrFun (hd i (Pi.single .ac p)) .c
    exact (L i).eq_zero_last _ (by simpa [h.ac_eq_zero, eabcc, eac0] using e.symm) (h.ret i _ _)
  have ebcac : d i .bc .ac = 0 := LinearMap.ext fun p => by
    have e := congrFun (hd i (Pi.single .bc p)) .c
    exact (L i).eq_zero_last _ (by simpa [eb, eabcc, ebc0] using e.symm) (h.ret i _ _)
  have eacab : d i .ac .ab = 0 := (K i).eq_zero_of_up_last (h.sec i _) fun p => by
    have e := congrFun (hd i (Pi.single .c p)) .ab
    simpa [hs i .none .ab rfl rfl, eca, ebcab] using e
  cases x <;> cases y <;> first
    | assumption | exact hs i _ _ rfl rfl | exact absurd ⟨rfl, rfl⟩ hxy
    | exact hdeg i _ _ (by decide)
    | exact h0 i | exact ea i | exact eb i | exact eab i | exact eabcb i | exact ebc0 i
    | exact ebcab i | exact h.bb_eq_zero i | exact h.ac_eq_zero i

include hdown hup in
/-- The case of steps up at the crossing passed and down at the others. -/
theorem eq_zero_down_up
    (hd : ∀ i v, crossMap (d i) ((K i).switchedDiff ![false, false, true] v) =
      (L i).switchedDiff ![true, false, false] (crossMap (d i) v))
    (hs : ∀ i x y, x.mask 2 = 1 → y.mask 0 = 0 → d i x y = 0)
    (hdeg : ∀ i x y, switchedHeight ![false, false, true] x ≠
      switchedHeight ![true, false, false] y → d i x y = 0)
    (i : ι) {x y : BraidCorner} (hxy : ¬(x = .abc ∧ y = .abc)) : d i x y = 0 := by
  obtain ⟨ea, eb, eab⟩ := h.thin_down hdown h0 hd hs
  have eca : ∀ i, d i .c .a = 0 := fun i => LinearMap.ext fun p => by
    rw [← (K i).turn_turnBack_apply p]
    have e := congrFun (hd i (Pi.single .ac ((K i).sec ((K i).turnBack p)))) .a
    simpa [h.sec] using e
  have e0ab i : d i .none .ab = 0 := h.of_ne i _ _ (by simp)
  have e0ac : ∀ i, d i .none .ac = 0 := fun i => LinearMap.ext fun p => by
    have e := congrFun (hd i (Pi.single .none p)) .a
    exact (L i).eq_zero _ (by simpa [h0, eca, e0ab] using e.symm) (h.ret i _ _)
  have ebabc := h.toTop fun i p => by
    have e := congrFun (hd i (Pi.single .b p)) .ac
    simpa [h.ret, e0ac, eb] using congrArg (L i).ret e
  have ebcab : ∀ i, d i .bc .ab = 0 := by
    obtain ⟨z, hz⟩ := h.bc_ab
    obtain rfl := hup (show IsDrop 2 .bc .b by decide) z fun i p => (m i).bc.injective <| by
      have e := congrFun (hd i (Pi.single .b p)) .ab
      simpa [ebabc, h.bb_eq_zero, e0ab, hz] using e
    exact fun i => (hz i).trans (zero_smul _ _)
  have eaabc : d i .a .abc = 0 := h.of_ne i _ _ (by simp)
  have eacac : d i .ac .ac = 0 := (K i).eq_zero_of_up (h.sec i _) fun p => by
    have e := congrFun (hd i (Pi.single .a p)) .ac
    simpa [h.ac_eq_zero, eaabc, e0ac] using e
  have eacab : d i .ac .ab = 0 := (K i).eq_zero_of_up (h.sec i _) fun p => by
    have e := congrFun (hd i (Pi.single .a p)) .ab
    simpa [ea, eaabc, e0ab] using e
  have ebcac : d i .bc .ac = 0 := LinearMap.ext fun p => by
    have e := congrFun (hd i (Pi.single .bc p)) .a
    exact (L i).eq_zero _ (by simpa [eca, ebcab, hs i .bc .none rfl rfl] using e.symm) (h.ret i _ _)
  cases x <;> cases y <;> first
    | assumption | exact hs i _ _ rfl rfl | exact absurd ⟨rfl, rfl⟩ hxy
    | exact hdeg i _ _ (by decide)
    | exact h0 i | exact ea i | exact eb i | exact eab i | exact eca i | exact e0ab i
    | exact e0ac i | exact ebabc i | exact ebcab i | exact h.bb_eq_zero i | exact h.ac_eq_zero i

include hdown hup in
/-- **A family of filtered chain maps that are zero without thick edges has no other entries than
those between the tops**, when they are as few as those of maps of degree zero in the disc. -/
theorem eq_zero {u s : Bool}
    (hd : ∀ i v, crossMap (d i) ((K i).switchedDiff ![u, u, s] v) =
      (L i).switchedDiff ![s, u, u] (crossMap (d i) v))
    (hs : ∀ i x y, x.mask 2 = (if s then 1 else 0) → y.mask 0 = (if s then 0 else 1) → d i x y = 0)
    (hdeg : ∀ i x y, switchedHeight ![u, u, s] x ≠ switchedHeight ![s, u, u] y → d i x y = 0)
    (i : ι) {x y : BraidCorner} (hxy : ¬(x = .abc ∧ y = .abc)) : d i x y = 0 := by
  cases u <;> cases s
  exacts [h.eq_zero_down_down hdown h0 hd hs hdeg i hxy,
    h.eq_zero_down_up hdown hup h0 hd hs hdeg i hxy,
    h.eq_zero_up_down hdown hup h0 hd hs hdeg i hxy, h.eq_zero_up_up hup h0 hd hs hdeg i hxy]

end HasFewEntries
end SplitMatch

end KhovanovStudies.LasagnaBraid

end
