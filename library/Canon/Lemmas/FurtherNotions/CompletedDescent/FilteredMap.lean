/-
Quasi-isomorphisms of complete filtered complexes.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.Transport

/-!
# Filtered quasi-isomorphisms

A map of complete filtered complexes is a quasi-isomorphism on every step of the filtrations if and
only if it is one on every quotient by a step.

* `IsChainMapOn.isQuasiIsoOn_iff`: quasi-isomorphisms have acyclic mapping cones.
* `IsCompleteTower.acyclic_iff`: acyclic steps and acyclic quotients.
* `isQuasiIsoOn_step_iff`: quasi-isomorphisms on steps and on quotients.
-/

/-- In a complete filtered complex every step is acyclic if and only if the quotient by every step
is. -/
theorem acyclic_step_iff {G : Type*} [AddCommGroup G] {E : ℕ → ℤ → Set G} {d : ℤ → G → G}
    (hE : ∀ k, IsComplexOn (E k) d) (hanti : ∀ k m, E (k + 1) m ⊆ E k m)
    (hsep : ∀ m a, (∀ k, a ∈ E k m) → a = 0)
    (hlim : ∀ m (a : ℕ → G), (∀ k, a k ∈ E 0 m) → (∀ k, a (k + 1) - a k ∈ E k m) →
      ∃ b, ∀ k, b - a k ∈ E k m) :
    (∀ k m, ∀ z ∈ E k m, d m z = 0 → ∃ w ∈ E k (m - 1), d (m - 1) w = z) ↔
      ∀ k m, ∀ z ∈ E 0 m, d m z ∈ E k (m + 1) → ∃ w ∈ E 0 (m - 1), z - d (m - 1) w ∈ E k m := by
  have hle (k : ℕ) (m : ℤ) : E k m ⊆ E 0 m := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hanti k m).trans ih
  constructor
  · intro h k m z hz hdz
    obtain ⟨v, hv, hdv⟩ := h k (m + 1) (d m z) hdz ((hE 0).d_d m z hz)
    rw [add_sub_cancel_right] at hv hdv
    obtain ⟨w, hw, hdw⟩ := h 0 m (z - v) ((hE 0).sub_mem m z hz v (hle k m hv))
      (by rw [(hE 0).d_sub m z hz v (hle k m hv), hdv, sub_self])
    exact ⟨w, hw, by rwa [hdw, sub_sub_cancel]⟩
  intro h
  have hzero (m : ℤ) (z : G) (hz : z ∈ E 0 m) (hdz : d m z = 0) :
      ∃ w ∈ E 0 (m - 1), d (m - 1) w = z := by
    have step (n : ℕ) (v : {v // v ∈ E 0 (m - 1) ∧ z - d (m - 1) v ∈ E n m}) :
        ∃ v' : {v // v ∈ E 0 (m - 1) ∧ z - d (m - 1) v ∈ E (n + 1) m},
          v'.1 - v.1 ∈ E n (m - 1) := by
      obtain ⟨v, hv, hzv⟩ := v
      obtain ⟨w, hw, hzw⟩ := h (n + 1) m _ (hle n m hzv) (by
        rw [(hE 0).d_sub m z hz _ ((hE 0).d_pred_mem hv), hdz, (hE 0).d_d_pred hv, sub_zero]
        exact (hE _).zero_mem _)
      obtain ⟨q, hq, hwq⟩ := h n (m - 1) w hw (by
        simpa using (hE n).sub_mem m _ hzv _ (hanti n m hzw))
      refine ⟨⟨v + (w - d (m - 1 - 1) q), (hE 0).add_mem hv (hle _ _ hwq), ?_⟩, by simpa using hwq⟩
      rwa [(hE 0).map_add hv (hle _ _ hwq), (hE 0).d_sub _ w hw _ ((hE 0).d_pred_mem hq),
        (hE 0).d_d_pred hq, sub_zero, ← sub_sub]
    choose next hnext using step
    let a (n : ℕ) : {v // v ∈ E 0 (m - 1) ∧ z - d (m - 1) v ∈ E n m} :=
      Nat.rec ⟨0, (hE 0).zero_mem _, by rwa [(hE 0).map_zero, sub_zero]⟩ next n
    obtain ⟨b, hb⟩ := hlim (m - 1) (fun n => (a n).1) (fun n => (a n).2.1) fun n => hnext n (a n)
    have hb0 : b ∈ E 0 (m - 1) := by simpa using (hE 0).add_mem (hb 0) (a 0).2.1
    refine ⟨b, hb0, (sub_eq_zero.1 (hsep m _ fun k => ?_)).symm⟩
    have := (hE k).sub_mem m _ (a k).2.2 _ ((hE k).d_pred_mem (hb k))
    rwa [(hE 0).d_sub _ b hb0 _ (a k).2.1, sub_sub_sub_cancel_right] at this
  intro k m z hz hdz
  obtain ⟨w, hw, rfl⟩ := hzero m z (hle k m hz) hdz
  obtain ⟨q, hq, hwq⟩ := h k (m - 1) w hw (by simpa only [sub_add_cancel] using hz)
  refine ⟨_, hwq, ?_⟩
  rw [(hE 0).d_sub (m - 1) w hw _ ((hE 0).d_pred_mem hq), (hE 0).d_d_pred hq, sub_zero]

section Cone

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {C : ℤ → Set A} {dC : ℤ → A → A}
  {D : ℤ → Set B} {dD : ℤ → B → B} {f : A → B}

/-- The map `f` is a chain map of the two complexes. -/
structure IsChainMapOn (C : ℤ → Set A) (dC : ℤ → A → A) (D : ℤ → Set B) (dD : ℤ → B → B)
    (f : A → B) : Prop where
  /-- The source is a complex. -/
  source : IsComplexOn C dC
  /-- The target is a complex. -/
  target : IsComplexOn D dD
  /-- The map keeps the degree. -/
  map_mem : ∀ m, ∀ c ∈ C m, f c ∈ D m
  /-- The map is additive. -/
  map_sub : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, f (a - b) = f a - f b
  /-- The map commutes with the differentials. -/
  map_d : ∀ m, ∀ c ∈ C m, f (dC m c) = dD m (f c)

/-- The differential of the mapping cone of `f`. -/
def coneDifferential (dC : ℤ → A → A) (dD : ℤ → B → B) (f : A → B) (m : ℤ) (p : A × B) : A × B :=
  (dC m p.1, f p.1 - dD (m - 1) p.2)

namespace IsChainMapOn

variable (h : IsChainMapOn C dC D dD f)
include h

/-- The mapping cone is a complex. -/
theorem cone : IsComplexOn (fun m => C m ×ˢ D (m - 1)) (coneDifferential dC dD f) where
  zero_mem m := ⟨h.source.zero_mem m, h.target.zero_mem _⟩
  sub_mem m p hp q hq := ⟨h.source.sub_mem m _ hp.1 _ hq.1, h.target.sub_mem _ _ hp.2 _ hq.2⟩
  d_mem m p hp := ⟨h.source.d_mem m _ hp.1, by
    rw [add_sub_cancel_right]
    exact h.target.sub_mem m _ (h.map_mem m _ hp.1) _ (h.target.d_pred_mem hp.2)⟩
  d_sub m p hp q hq := Prod.ext (h.source.d_sub m _ hp.1 _ hq.1) (by
    change f (p.1 - q.1) - dD (m - 1) (p.2 - q.2) =
      f p.1 - dD (m - 1) p.2 - (f q.1 - dD (m - 1) q.2)
    rw [h.map_sub m _ hp.1 _ hq.1, h.target.d_sub _ _ hp.2 _ hq.2]
    abel)
  d_d m p hp := Prod.ext (h.source.d_d m _ hp.1) (by
    change f (dC m p.1) - dD (m + 1 - 1) (f p.1 - dD (m - 1) p.2) = 0
    rw [add_sub_cancel_right, h.map_d m _ hp.1, h.target.d_sub m _ (h.map_mem m _ hp.1) _
      (h.target.d_pred_mem hp.2), h.target.d_d_pred hp.2, sub_zero, sub_self])

/-- A chain map is a quasi-isomorphism when its mapping cone is acyclic. -/
theorem isQuasiIsoOn_iff : IsQuasiIsoOn C dC D dD f ↔ ∀ m, ∀ z ∈ C m ×ˢ D (m - 1),
    coneDifferential dC dD f m z = 0 →
      ∃ w ∈ C (m - 1) ×ˢ D (m - 1 - 1), coneDifferential dC dD f (m - 1) w = z := by
  have hf : f 0 = 0 := by
    simpa using h.map_sub 0 0 (h.source.zero_mem 0) 0 (h.source.zero_mem 0)
  refine ⟨fun hq m => ?_, fun hq => ⟨h.source, h.target, h.map_mem, h.map_sub, h.map_d,
    fun m x hx hdx => ?_, fun m c hc hdc y hy hcy => ?_⟩⟩
  · rintro ⟨c, y⟩ ⟨hc, hy⟩ hz
    obtain ⟨hdc, hcy⟩ := Prod.ext_iff.1 hz
    obtain ⟨b, hb, rfl⟩ := hq.exists_primitive m c hc hdc y hy (sub_eq_zero.1 hcy)
    obtain ⟨a, ha, hda, x, hx, hax⟩ := hq.exists_cocycle (m - 1) (y - f b)
      (h.target.sub_mem _ _ hy _ (h.map_mem _ b hb)) (by
        rw [h.target.d_sub _ _ hy _ (h.map_mem _ b hb), ← h.map_d _ b hb, ← sub_eq_zero.1 hcy,
          sub_self])
    have hab := h.map_sub _ _ (h.source.add_mem ha hb) b hb
    rw [add_sub_cancel_right] at hab
    refine ⟨(a + b, x), ⟨h.source.add_mem ha hb, hx⟩, Prod.ext ?_ ?_⟩
    · exact (h.source.map_add ha hb).trans (by rw [hda, zero_add])
    · change f (a + b) - dD (m - 1 - 1) x = y
      rw [← hax, hab]
      abel
  · obtain ⟨⟨c, y⟩, ⟨hc, hy⟩, hz⟩ := hq (m + 1) (0, x) ⟨h.source.zero_mem _, by
      rwa [add_sub_cancel_right]⟩ (Prod.ext (h.source.map_zero _) (by
        change f 0 - dD (m + 1 - 1) x = 0
        rw [add_sub_cancel_right, hf, hdx, sub_zero]))
    simp only [add_sub_cancel_right] at hc hy hz
    obtain ⟨hdc, hcy⟩ := Prod.ext_iff.1 hz
    exact ⟨c, hc, hdc, y, hy, by
      rw [← show f c - dD (m - 1) y = x from hcy, sub_sub_cancel]⟩
  · obtain ⟨⟨b, x⟩, ⟨hb, -⟩, hz⟩ := hq m (c, y) ⟨hc, hy⟩ (Prod.ext hdc (sub_eq_zero.2 hcy))
    exact ⟨b, hb, (Prod.ext_iff.1 hz).1⟩

end IsChainMapOn

end Cone

section Steps

variable {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B']

/-- The complex `C 0` is complete for the filtration with the steps `C k`, and the maps `t k` are
those onto the quotients `C' k` by them. -/
structure IsCompleteTower (C : ℕ → ℤ → Set A) (d : ℤ → A → A) (C' : ℕ → ℤ → Set A')
    (d' : ℕ → ℤ → A' → A') (t : ℕ → ℤ → A →+ A') : Prop where
  /-- Zero lies in every piece. -/
  zero_mem : ∀ m, 0 ∈ C 0 m
  /-- The pieces are closed under differences. -/
  sub_mem : ∀ m, ∀ a ∈ C 0 m, ∀ b ∈ C 0 m, a - b ∈ C 0 m
  /-- The differential has degree one. -/
  d_mem : ∀ m, ∀ a ∈ C 0 m, d m a ∈ C 0 (m + 1)
  /-- The maps are onto the quotients. -/
  image_eq : ∀ k m, t k m '' C 0 m = C' k m
  /-- The steps are the kernels. -/
  mem_iff : ∀ k m a, a ∈ C k m ↔ a ∈ C 0 m ∧ t k m a = 0
  /-- The maps commute with the differentials. -/
  map_d : ∀ k m, ∀ a ∈ C 0 m, t k (m + 1) (d m a) = d' k m (t k m a)
  /-- The steps decrease. -/
  anti : ∀ k m, C (k + 1) m ⊆ C k m
  /-- Limits are unique. -/
  eq_zero : ∀ m a, (∀ k, a ∈ C k m) → a = 0
  /-- Limits exist. -/
  exists_limit : ∀ m (a : ℕ → A), (∀ k, a k ∈ C 0 m) → (∀ k, a (k + 1) - a k ∈ C k m) →
    ∃ b, ∀ k, b - a k ∈ C k m

namespace IsCompleteTower

variable {C : ℕ → ℤ → Set A} {d : ℤ → A → A} {C' : ℕ → ℤ → Set A'} {d' : ℕ → ℤ → A' → A'}
  {t : ℕ → ℤ → A →+ A'} (h : IsCompleteTower C d C' d' t)
include h

/-- Elements with the same classes modulo all steps are equal. -/
theorem ext {m : ℤ} {a b : A} (ha : a ∈ C 0 m) (hb : b ∈ C 0 m) (hab : ∀ k, t k m a = t k m b) :
    a = b :=
  sub_eq_zero.1 (h.eq_zero m _ fun k => (h.mem_iff k m _).2
    ⟨h.sub_mem m a ha b hb, by rw [map_sub, hab, sub_self]⟩)

/-- The steps are complexes if the quotients are. -/
theorem isComplexOn (hC : ∀ k, IsComplexOn (C' k) (d' k)) (k : ℕ) : IsComplexOn (C k) d := by
  have ht (k : ℕ) {m : ℤ} {a : A} (ha : a ∈ C 0 m) : t k m a ∈ C' k m :=
    h.image_eq k m ▸ Set.mem_image_of_mem _ ha
  constructor
  · exact fun m => (h.mem_iff k m 0).2 ⟨h.zero_mem m, map_zero _⟩
  · intro m a ha b hb
    rw [h.mem_iff] at ha hb ⊢
    exact ⟨h.sub_mem m a ha.1 b hb.1, by rw [map_sub, ha.2, hb.2, sub_zero]⟩
  · intro m a ha
    rw [h.mem_iff] at ha ⊢
    exact ⟨h.d_mem m a ha.1, by rw [h.map_d k m a ha.1, ha.2, (hC k).map_zero]⟩
  · intro m a ha b hb
    have ha := ((h.mem_iff k m a).1 ha).1
    have hb := ((h.mem_iff k m b).1 hb).1
    refine h.ext (h.d_mem m _ (h.sub_mem m a ha b hb))
      (h.sub_mem _ _ (h.d_mem m a ha) _ (h.d_mem m b hb)) fun k => ?_
    rw [h.map_d k m _ (h.sub_mem m a ha b hb), map_sub, map_sub, h.map_d k m a ha, h.map_d k m b hb,
      (hC k).d_sub m _ (ht k ha) _ (ht k hb)]
  · intro m a ha
    have ha := ((h.mem_iff k m a).1 ha).1
    refine h.ext (h.d_mem _ _ (h.d_mem m a ha)) (h.zero_mem _) fun k => ?_
    rw [h.map_d k _ _ (h.d_mem m a ha), h.map_d k m a ha, (hC k).d_d m _ (ht k ha), map_zero]

/-- The quotients are complexes if the steps are. -/
theorem isComplexOn_quotient (hC : IsComplexOn (C 0) d) (k : ℕ) : IsComplexOn (C' k) (d' k) := by
  obtain e : C' k = fun m => t k m '' C 0 m := funext fun m => (h.image_eq k m).symm
  rw [e]
  constructor
  · exact fun m => ⟨0, h.zero_mem m, map_zero _⟩
  · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a - b, h.sub_mem m a ha b hb, map_sub _ _ _⟩
  · rintro m _ ⟨a, ha, rfl⟩
    exact ⟨d m a, h.d_mem m a ha, h.map_d k m a ha⟩
  · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_sub, ← h.map_d k m _ (h.sub_mem m a ha b hb), hC.d_sub m a ha b hb, map_sub,
      h.map_d k m a ha, h.map_d k m b hb]
  · rintro m _ ⟨a, ha, rfl⟩
    rw [← h.map_d k m a ha, ← h.map_d k _ _ (h.d_mem m a ha), hC.d_d m a ha, map_zero]

/-- Every step is acyclic if and only if every quotient is. -/
theorem acyclic_iff (hC : ∀ k, IsComplexOn (C k) d) :
    (∀ k m, ∀ z ∈ C k m, d m z = 0 → ∃ w ∈ C k (m - 1), d (m - 1) w = z) ↔
      ∀ k m, ∀ z ∈ C' k m, d' k m z = 0 → ∃ w ∈ C' k (m - 1), d' k (m - 1) w = z := by
  have hpred {k : ℕ} {m : ℤ} {w : A} (hw : w ∈ C 0 (m - 1)) :
      t k m (d (m - 1) w) = d' k (m - 1) (t k (m - 1) w) := by
    simpa only [sub_add_cancel] using h.map_d k (m - 1) w hw
  refine (acyclic_step_iff hC h.anti h.eq_zero h.exists_limit).trans
    (forall₂_congr fun k m => ⟨fun hm => ?_, fun hm z hz hdz => ?_⟩)
  · rw [← h.image_eq k m]
    rintro _ ⟨z, hz, rfl⟩ hdz
    obtain ⟨w, hw, hzw⟩ := hm z hz ((h.mem_iff k _ _).2
      ⟨h.d_mem m z hz, by rw [h.map_d k m z hz, hdz]⟩)
    refine ⟨_, h.image_eq k _ ▸ Set.mem_image_of_mem _ hw, ?_⟩
    rw [← hpred hw, eq_comm, ← sub_eq_zero, ← map_sub]
    exact ((h.mem_iff k m _).1 hzw).2
  · obtain ⟨w', hw', hdw⟩ := hm (t k m z) (h.image_eq k m ▸ Set.mem_image_of_mem _ hz)
      (by rw [← h.map_d k m z hz, ((h.mem_iff k _ _).1 hdz).2])
    rw [← h.image_eq] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    exact ⟨w, hw, (h.mem_iff k m _).2 ⟨h.sub_mem m z hz _ ((hC 0).d_pred_mem hw), by
      rw [map_sub, hpred hw, hdw, sub_self]⟩⟩

end IsCompleteTower

variable {C : ℕ → ℤ → Set A} {dC : ℤ → A → A} {C' : ℕ → ℤ → Set A'} {dC' : ℕ → ℤ → A' → A'}
  {t : ℕ → ℤ → A →+ A'} {D : ℕ → ℤ → Set B} {dD : ℤ → B → B} {D' : ℕ → ℤ → Set B'}
  {dD' : ℕ → ℤ → B' → B'} {s : ℕ → ℤ → B →+ B'} {f : A → B} {f' : A' → B'}

/-- The mapping cones of a map of complete filtered complexes. -/
theorem IsCompleteTower.cone (hC : IsCompleteTower C dC C' dC' t)
    (hD : IsCompleteTower D dD D' dD' s)
    (hf : ∀ m, ∀ c ∈ C 0 m, ∀ k, s k m (f c) = f' (t k m c))
    (h : IsChainMapOn (C 0) dC (D 0) dD f) :
    IsCompleteTower (fun k m => C k m ×ˢ D k (m - 1)) (coneDifferential dC dD f)
      (fun k m => C' k m ×ˢ D' k (m - 1)) (fun k => coneDifferential (dC' k) (dD' k) f')
      (fun k m => (t k m).prodMap (s k (m - 1))) where
  zero_mem := h.cone.zero_mem
  sub_mem := h.cone.sub_mem
  d_mem := h.cone.d_mem
  image_eq k m := by
    rw [← hC.image_eq, ← hD.image_eq]
    exact Set.prodMap_image_prod _ _ _ _
  mem_iff k m p := by
    rw [Set.mem_prod, hC.mem_iff, hD.mem_iff, Set.mem_prod, Prod.ext_iff]
    exact and_and_and_comm
  map_d k m p hp := Prod.ext (hC.map_d k m _ hp.1) (by
    change s k (m + 1 - 1) (f p.1 - dD (m - 1) p.2) =
      f' (t k m p.1) - dD' k (m - 1) (s k (m - 1) p.2)
    rw [add_sub_cancel_right, map_sub, hf m _ hp.1, ← hD.map_d k _ _ hp.2, sub_add_cancel])
  anti k m := Set.prod_mono (hC.anti k m) (hD.anti k _)
  eq_zero m p hp := Prod.ext (hC.eq_zero m _ fun k => (hp k).1) (hD.eq_zero _ _ fun k => (hp k).2)
  exists_limit m p hp hp' := by
    obtain ⟨a, ha⟩ := hC.exists_limit m (fun k => (p k).1) (fun k => (hp k).1) fun k => (hp' k).1
    obtain ⟨b, hb⟩ := hD.exists_limit _ (fun k => (p k).2) (fun k => (hp k).2) fun k => (hp' k).2
    exact ⟨(a, b), fun k => ⟨ha k, hb k⟩⟩

/-- **Filtered quasi-isomorphisms.**  A map of complete filtered complexes is a quasi-isomorphism on
every step of the filtrations if and only if it is one on every quotient by a step. -/
theorem isQuasiIsoOn_step_iff (hC : IsCompleteTower C dC C' dC' t)
    (hD : IsCompleteTower D dD D' dD' s)
    (hf : ∀ m, ∀ c ∈ C 0 m, f c ∈ D 0 m ∧ ∀ k, s k m (f c) = f' (t k m c)) :
    (∀ k, IsQuasiIsoOn (C k) dC (D k) dD f) ↔
      ∀ k, IsQuasiIsoOn (C' k) (dC' k) (D' k) (dD' k) f' := by
  have key (h : ∀ k, IsChainMapOn (C k) dC (D k) dD f)
      (h' : ∀ k, IsChainMapOn (C' k) (dC' k) (D' k) (dD' k) f') :
      (∀ k, IsQuasiIsoOn (C k) dC (D k) dD f) ↔
        ∀ k, IsQuasiIsoOn (C' k) (dC' k) (D' k) (dD' k) f' :=
    (forall_congr' fun k => (h k).isQuasiIsoOn_iff).trans
      (((hC.cone hD (fun m c hc => (hf m c hc).2) (h 0)).acyclic_iff fun k => (h k).cone).trans
        (forall_congr' fun k => (h' k).isQuasiIsoOn_iff.symm))
  constructor
  · intro h
    refine (key (fun k => ⟨(h k).source, (h k).target, (h k).map_mem, (h k).map_sub, (h k).map_d⟩)
      fun k => ⟨hC.isComplexOn_quotient (h 0).source k, hD.isComplexOn_quotient (h 0).target k,
        fun m => ?_, fun m => ?_, fun m => ?_⟩).1 h
    · rw [← hC.image_eq, ← hD.image_eq]
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨f c, (hf m c hc).1, (hf m c hc).2 k⟩
    · rw [← hC.image_eq]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_sub, ← (hf m _ (hC.sub_mem m a ha b hb)).2, (h 0).map_sub m a ha b hb, map_sub,
        (hf m a ha).2, (hf m b hb).2]
    · rw [← hC.image_eq]
      rintro _ ⟨c, hc, rfl⟩
      rw [← hC.map_d k m c hc, ← (hf _ _ (hC.d_mem m c hc)).2, (h 0).map_d m c hc,
        hD.map_d k m _ (hf m c hc).1, (hf m c hc).2]
  · intro h
    have ht (k : ℕ) {m : ℤ} {a : A} (ha : a ∈ C 0 m) : t k m a ∈ C' k m :=
      hC.image_eq k m ▸ Set.mem_image_of_mem _ ha
    refine (key (fun k => ⟨hC.isComplexOn (fun k => (h k).source) k,
      hD.isComplexOn (fun k => (h k).target) k, fun m c hc => ?_, fun m a ha b hb => ?_,
      fun m c hc => ?_⟩) fun k =>
        ⟨(h k).source, (h k).target, (h k).map_mem, (h k).map_sub, (h k).map_d⟩).2 h
    · rw [hC.mem_iff] at hc
      refine (hD.mem_iff k m _).2 ⟨(hf m c hc.1).1, ?_⟩
      rw [(hf m c hc.1).2, hc.2]
      simpa using (h k).map_sub m 0 ((h k).source.zero_mem m) 0 ((h k).source.zero_mem m)
    · have ha := ((hC.mem_iff k m a).1 ha).1
      have hb := ((hC.mem_iff k m b).1 hb).1
      refine hD.ext (hf m _ (hC.sub_mem m a ha b hb)).1
        (hD.sub_mem m _ (hf m a ha).1 _ (hf m b hb).1) fun k => ?_
      rw [(hf m _ (hC.sub_mem m a ha b hb)).2, map_sub, map_sub, (hf m a ha).2, (hf m b hb).2,
        (h k).map_sub m _ (ht k ha) _ (ht k hb)]
    · have hc := ((hC.mem_iff k m c).1 hc).1
      refine hD.ext (hf _ _ (hC.d_mem m c hc)).1 (hD.d_mem m _ (hf m c hc).1) fun k => ?_
      rw [(hf _ _ (hC.d_mem m c hc)).2, hC.map_d k m c hc, (h k).map_d m _ (ht k hc),
        hD.map_d k m _ (hf m c hc).1, (hf m c hc).2]

end Steps
