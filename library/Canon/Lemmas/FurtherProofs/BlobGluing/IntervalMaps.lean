import Canon.Lemmas.StatementNotions.OneBall.Affine
import Canon.Lemmas.StatementNotions.OneBall.Ends
import Canon.Lemmas.StatementNotions.OneBall.Maps

/-!
# Restricting and gluing homeomorphisms of intervals

## Main definitions

* `PLBlob.OneBall.Restricts f g`: the homeomorphism `g` is a restriction of `f`.

## Main results

* `PLBlob.OneBall.exists_restricts`: homeomorphisms restrict to subintervals.
* `PLBlob.OneBall.exists_glue`: homeomorphisms of adjacent intervals are glued.
* `PLBlob.OneBall.exists_restricts_id`: a homeomorphism of intervals inside the unit interval
  extends to one of the unit interval that is the identity near `1`.
-/

open CategoryTheory Set

namespace PLBlob.OneBall

/-- The homeomorphism `g` is the restriction of `f` to a subinterval. -/
def Restricts {J J' K K' : OneBall} (f : J ⟶ J') (g : K ⟶ K') : Prop :=
  ∀ (x : K.carrier) (y : J.carrier), (x : ℝ) = y → (g.1 x : ℝ) = f.1 y

/-- Homeomorphisms restrict to subintervals. -/
theorem exists_restricts {J J' K : OneBall} (f : J ⟶ J') (h : K.carrier ⊆ J.carrier) :
    ∃ (K' : OneBall) (g : K ⟶ K'), K'.1.fst = f.1 ⟨_, h K.first.2⟩ ∧
      K'.1.snd = f.1 ⟨_, h K.last.2⟩ ∧ Restricts f g := by
  have hf : StrictMono f.1 := f.2.strictMono_of_injective (EquivLike.injective f.1)
  have hlt : (f.1 ⟨_, h K.first.2⟩ : ℝ) < f.1 ⟨_, h K.last.2⟩ := hf K.2
  let g (x : K.carrier) : (mk hlt).carrier :=
    ⟨f.1 (inclusion h x), f.2 x.2.1, f.2 x.2.2⟩
  obtain ⟨g', hg'⟩ := exists_hom K.2 hlt g ((isPL_iff_val fun _ => rfl).1
    (f.1.isPL.comp (isPL_inclusion h))) (fun x y hxy => hf hxy) rfl rfl
  exact ⟨mk hlt, g', rfl, rfl, fun x y hxy => (congrArg Subtype.val (hg' x)).trans
    (congrArg (fun y => (f.1 y : ℝ)) (Subtype.ext hxy))⟩

variable {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b') (hbc' : b' < c')

/-- Homeomorphisms of adjacent intervals are glued. -/
theorem exists_glue (f : mk hab ⟶ mk hab') (g : mk hbc ⟶ mk hbc') :
    ∃ h : mk (hab.trans hbc) ⟶ mk (hab'.trans hbc'), Restricts h f ∧ Restricts h g := by
  have hf : StrictMono f.1 := f.2.strictMono_of_injective (EquivLike.injective f.1)
  have hg : StrictMono g.1 := g.2.strictMono_of_injective (EquivLike.injective g.1)
  -- the retractions of the union to the two intervals
  let r (x : Icc a c) : Icc a b := ⟨min x b, le_min x.2.1 hab.le, min_le_right _ _⟩
  let s (x : Icc a c) : Icc b c := ⟨max x b, le_max_right _ _, max_le x.2.2 hbc.le⟩
  have hfb : (f.1 ⟨b, right_mem_Icc.2 hab.le⟩ : ℝ) = b' := congrArg Subtype.val (map_last f)
  have hgb : (g.1 ⟨b, left_mem_Icc.2 hbc.le⟩ : ℝ) = b' := congrArg Subtype.val (map_first g)
  have hr {x : Icc a c} (hx : b ≤ x) : (f.1 (r x) : ℝ) = b' :=
    (congrArg (fun y => (f.1 y : ℝ)) (Subtype.ext (min_eq_right hx))).trans hfb
  have hs {x : Icc a c} (hx : x ≤ b) : (g.1 (s x) : ℝ) = b' :=
    (congrArg (fun y => (g.1 y : ℝ)) (Subtype.ext (max_eq_right hx))).trans hgb
  have hfr (x) : a' ≤ f.1 (r x) ∧ (f.1 (r x) : ℝ) ≤ b' := (f.1 (r x)).2
  have hgs (x) : b' ≤ g.1 (s x) ∧ (g.1 (s x) : ℝ) ≤ c' := (g.1 (s x)).2
  let h (x : Icc a c) : Icc a' c' := ⟨f.1 (r x) + g.1 (s x) - b', by
    linarith [(hfr x).1, (hgs x).1], by linarith [(hfr x).2, (hgs x).2]⟩
  have hle {x : Icc a c} (hx : x ≤ b) : (h x : ℝ) = f.1 (r x) := by
    change (f.1 (r x) + g.1 (s x) - b' : ℝ) = _
    rw [hs hx, add_sub_cancel_right]
  have hge {x : Icc a c} (hx : b ≤ x) : (h x : ℝ) = g.1 (s x) := by
    change (f.1 (r x) + g.1 (s x) - b' : ℝ) = _
    rw [hr hx, add_sub_cancel_left]
  have hc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} (q : P) :
      IsPL fun _ : Icc a c => q :=
    isPL_of_affine continuous_const (AffineMap.const ℝ _ (q : V)) fun _ => rfl
  have hrPL : IsPL r := .of_eq_or (f := id) (g := fun _ => (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b))
    isPL_id (hc _) (by fun_prop) fun x => min_choice _ _
  have hsPL : IsPL s := .of_eq_or (f := id) (g := fun _ => (⟨b, left_mem_Icc.2 hbc.le⟩ : Icc b c))
    isPL_id (hc _) (by fun_prop) fun x => max_choice _ _
  have h1 := f.1.isPL.comp hrPL
  have h2 := g.1.isPL.comp hsPL
  have hPL : IsPL h := .of_eq_or h1 h2 (((h1.continuous.subtype_val.add
    h2.continuous.subtype_val).sub continuous_const).subtype_mk _) fun x =>
      (le_total (x : ℝ) b).imp hle hge
  have hm : StrictMono h := fun x y hxy => by
    have h3 : (f.1 (r x) : ℝ) ≤ f.1 (r y) := f.2 (min_le_min_right b hxy.le)
    have h4 : (g.1 (s x) : ℝ) ≤ g.1 (s y) := g.2 (max_le_max_right b hxy.le)
    have h5 : (f.1 (r x) : ℝ) < f.1 (r y) ∨ (g.1 (s x) : ℝ) < g.1 (s y) := by
      rcases lt_or_ge (x : ℝ) b with hx | hx
      · exact .inl (hf (show min (x : ℝ) b < min (y : ℝ) b from
          lt_min ((min_le_left _ _).trans_lt hxy) ((min_le_left _ _).trans_lt hx)))
      · exact .inr (hg (show max (x : ℝ) b < max (y : ℝ) b from
          max_lt (lt_max_of_lt_left hxy) (lt_max_of_lt_left (hx.trans_lt hxy))))
    change (f.1 (r x) + g.1 (s x) - b' : ℝ) < f.1 (r y) + g.1 (s y) - b'
    rcases h5 with h5 | h5 <;> linarith
  obtain ⟨h', hh'⟩ := exists_hom (hab.trans hbc) (hab'.trans hbc') h hPL hm
    ((hle hab.le).trans ((congrArg (fun y => (f.1 y : ℝ)) (Subtype.ext (min_eq_left hab.le))).trans
      (congrArg Subtype.val (map_first f))))
    ((hge hbc.le).trans ((congrArg (fun y => (g.1 y : ℝ)) (Subtype.ext (max_eq_left hbc.le))).trans
      (congrArg Subtype.val (map_last g))))
  refine ⟨h', fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have hy : (y : ℝ) ≤ b := hxy ▸ x.2.2
    rw [hh', hle hy]
    exact congrArg (fun y => (f.1 y : ℝ)) (Subtype.ext (hxy.trans (min_eq_left hy).symm))
  · have hy : b ≤ (y : ℝ) := hxy ▸ x.2.1
    rw [hh', hge hy]
    exact congrArg (fun y => (g.1 y : ℝ)) (Subtype.ext (hxy.trans (max_eq_left hy).symm))

theorem Restricts.trans {J J' K K' L L' : OneBall} {f : J ⟶ J'} {g : K ⟶ K'} {h : L ⟶ L'}
    (hfg : Restricts f g) (hgh : Restricts g h) (hL : L.carrier ⊆ K.carrier) : Restricts f h :=
  fun x y hxy => (hgh x ⟨x, hL x.2⟩ rfl).trans (hfg ⟨x, hL x.2⟩ y hxy)

/-- A homeomorphism of intervals inside the unit interval extends to a homeomorphism of the unit
interval that is the identity near `1`. -/
theorem exists_restricts_id {K K' : OneBall} (g : K ⟶ K') (h0 : 0 < K.1.fst) (h1 : K.1.snd < 1)
    (h0' : 0 < K'.1.fst) (h1' : K'.1.snd < 1) : ∃ (f : unit ⟶ unit) (m : ℝ) (hm : m < 1), 0 ≤ m ∧
      Restricts f g ∧ Restricts f (𝟙 (mk hm)) := by
  obtain ⟨m, hm, hm1⟩ := exists_between (max_lt h1 h1')
  have hK : K.1.snd < m := (le_max_left _ _).trans_lt hm
  have hK' : K'.1.snd < m := (le_max_right _ _).trans_lt hm
  obtain ⟨a⟩ := nonempty_hom (mk h0) (mk h0')
  obtain ⟨b⟩ := nonempty_hom (mk hK) (mk hK')
  obtain ⟨f₁, -, h₁⟩ := exists_glue h0 K.2 h0' K'.2 a g
  obtain ⟨f₂, -, h₂⟩ := exists_glue hK hm1 hK' hm1 b (𝟙 _)
  obtain ⟨f, hf₁, hf₂⟩ := exists_glue (h0.trans K.2) (hK.trans hm1) (h0'.trans K'.2)
    (hK'.trans hm1) f₁ f₂
  exact ⟨f, m, hm1, (h0.trans (K.2.trans hK)).le, hf₁.trans h₁ (Icc_subset_Icc_left h0.le),
    hf₂.trans h₂ (Icc_subset_Icc_left hK.le)⟩

section

universe v u

variable {C : Type u} [Category.{v} C] (F : OneBall ⥤ C)
  (P : ∀ {J J' : OneBall}, J.carrier ⊆ J'.carrier → (F.obj J ⟶ F.obj J'))

/-- **Embeddings of the unit interval act trivially**, if the inclusions of intervals are invertible
and commute with homeomorphisms. -/
theorem map_comp_eq_id (hP : ∀ {J J' : OneBall} (h : J.carrier ⊆ J'.carrier), IsIso (P h))
    (P_comp : ∀ {J J' J'' : OneBall} (h : J.carrier ⊆ J'.carrier) (h' : J'.carrier ⊆ J''.carrier),
      P h ≫ P h' = P (h.trans h'))
    (P_map : ∀ {J J' K K' : OneBall} (h : J.carrier ⊆ J'.carrier) (h' : K.carrier ⊆ K'.carrier)
      (f : J ⟶ K) (f' : J' ⟶ K'), Restricts f' f → P h ≫ F.map f' = F.map f ≫ P h')
    {J : OneBall} (h : J.carrier ⊆ unit.carrier) (f : unit ⟶ J) : F.map f ≫ P h = 𝟙 _ := by
  let K : OneBall := mk (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
  have h3 : (0 : ℝ) < 1 / 3 := by norm_num
  have h4 : (2 / 3 : ℝ) < 1 := by norm_num
  have hK : K.carrier ⊆ unit.carrier := Icc_subset_Icc h3.le h4.le
  have hf : StrictMono f.1 := f.2.strictMono_of_injective (EquivLike.injective f.1)
  obtain ⟨K', g, h0, h1, hg⟩ := exists_restricts f hK
  have hJ := (Icc_subset_Icc_iff J.2.le).1 h
  have h0' : 0 < K'.1.fst := h0 ▸ hJ.1.trans_lt ((f.1 unit.first).2.1.trans_lt
    (Subtype.coe_lt_coe.2 (hf (show unit.first < ⟨1 / 3, _⟩ from h3))))
  have h1' : K'.1.snd < 1 := h1 ▸ (Subtype.coe_lt_coe.2 (hf (show ⟨2 / 3, _⟩ < unit.last from
    h4))).trans_le ((f.1 unit.last).2.2.trans hJ.2)
  have hK' : K'.carrier ⊆ J.carrier := Icc_subset_Icc (h0 ▸ (f.1 _).2.1) (h1 ▸ (f.1 _).2.2)
  obtain ⟨f', m, hm, hm0, hg', hi⟩ := exists_restricts_id g h3 h4 h0' h1'
  have hL : (mk hm).carrier ⊆ unit.carrier := Icc_subset_Icc_left hm0
  have := hP hK
  have := hP hL
  have e : F.map f ≫ P h = F.map f' := by
    rw [← cancel_epi (P hK), ← Category.assoc, P_map hK hK' g f hg, Category.assoc, P_comp,
      P_map hK (hK'.trans h) g f' hg']
  rw [e, ← cancel_epi (P hL), P_map hL hL _ f' hi, F.map_id, Category.id_comp, Category.comp_id]

end

end PLBlob.OneBall
