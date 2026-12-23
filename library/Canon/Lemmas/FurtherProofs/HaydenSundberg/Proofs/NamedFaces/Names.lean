/-
Exchanges of tetrahedra with new names for the new faces.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NamedFaces.Exchange

/-!
# New names

When no three faces have one name, an exchange of tetrahedra can be checked at the tetrahedra that
take part: the faces between the new ones get names that have not been used.

## Main results

* `FurtherProofs.HaydenSundberg.NamedTetra.IsExchange.nonempty_homeomorph`
* `FurtherProofs.HaydenSundberg.NamedTetra.IsExchange.isNamed`
* `FurtherProofs.HaydenSundberg.NamedTetra.isFourSimplex_of_faces`
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg.NamedTetra

/-- Faces are opposite their last corner, their names are below `N`, and no three faces have one
name. -/
structure IsNamed (f : Slots) (N : ℕ) : Prop where
  last : ∀ i, ∀ X ∈ f i, ∀ a, X.order a 3 = a
  lt : ∀ i, ∀ X ∈ f i, ∀ a, X.name a < N
  twice : ∀ i, ∀ X ∈ f i, ∀ a, ∀ j, ∀ Y ∈ f j, ∀ b, ∀ k, ∀ Z ∈ f k, ∀ c, X.name a = Y.name b →
    X.name a = Z.name c → (i = j ∧ a = b) ∨ (i = k ∧ a = c) ∨ (j = k ∧ b = c)

variable {f f' : Slots} {S S' : Finset (Fin 5)} {s : Fin 5 → ℕ} {T : Fin 5 → NamedTetra}
  {l : Fin 5 → Fin 4 → Fin 5} {N N' : ℕ}

/-- The tetrahedra opposite `S` in their slots are replaced by those opposite `S'`, whose common
faces have new names. -/
structure IsExchange (f f' : Slots) (S S' : Finset (Fin 5)) (s : Fin 5 → ℕ)
    (T : Fin 5 → NamedTetra) (l : Fin 5 → Fin 4 → Fin 5) (N N' : ℕ) : Prop where
  mem_iff : ∀ u, u ∈ S ↔ u ∉ S'
  nonempty : S.Nonempty
  nonempty' : S'.Nonempty
  le : N ≤ N'
  slot : ∀ v ∈ S, f (s v) = some (T v)
  slot' : ∀ v ∈ S', f' (s v) = some (T v)
  injOn : Set.InjOn s S
  injOn' : Set.InjOn s S'
  rest : ∀ i, ∀ X ∈ f i, (∀ v ∈ S, s v ≠ i) → f' i = some X ∧ ∀ v ∈ S', s v ≠ i
  rest' : ∀ i, ∀ X ∈ f' i, (∀ v ∈ S', s v ≠ i) → f i = some X ∧ ∀ v ∈ S, s v ≠ i
  new : ∀ v ∈ S', ∀ a, l v a ∈ S' → N ≤ (T v).name a ∧ (T v).name a < N'
  eq_of_new : ∀ v ∈ S', ∀ a, l v a ∈ S' → ∀ w ∈ S', ∀ b, l w b ∈ S' → (T w).name b = (T v).name a →
    (w = v ∧ b = a) ∨ (w = l v a ∧ l w b = v)
  ideal : ∀ v ∈ S, ∀ b, (T v).ideal b → ∃ w ∈ S', ∃ c, (T w).ideal c ∧ l w c = l v b
  ideal' : ∀ v ∈ S', ∀ b, (T v).ideal b → ∃ w ∈ S, ∃ c, (T w).ideal c ∧ l w c = l v b

namespace IsExchange

variable (h : IsExchange f f' S S' s T l N N') (hT : IsFourSimplex T l) (hf : IsNamed f N)
include h hT hf

theorem isPart : IsPart f f' S S' s T l where
  slot := h.slot
  injOn := h.injOn
  rest := h.rest
  ideal := h.ideal
  inner v hv a ha k Z hZ c hn := by
    obtain ⟨b, hb⟩ := hT.exists_apply_eq (hT.ne v a).symm
    rcases hf.twice _ _ (h.slot v hv) a _ _ (h.slot _ ha) b k Z hZ c (hT.name_eq v _ a b rfl hb)
      hn.symm with e | e | e
    · exact absurd (h.injOn hv ha e.1).symm (hT.ne v a)
    · exact .inl ⟨e.1.symm, e.2.symm⟩
    · exact .inr ⟨e.1.symm, e.2 ▸ hb⟩

/-- The name of a face that an old and a new tetrahedron have in common is old. -/
theorem name_lt {v : Fin 5} {a : Fin 4} (ha : l v a ∉ S') : (T v).name a < N := by
  obtain ⟨b, hb⟩ := hT.exists_apply_eq (hT.ne v a).symm
  rw [hT.name_eq v _ a b rfl hb]
  exact hf.lt _ _ (h.slot _ ((h.mem_iff _).2 ha)) b

theorem isPart' : IsPart f' f S' S s T l where
  slot := h.slot'
  injOn := h.injOn'
  rest := h.rest'
  ideal := h.ideal'
  inner v hv a ha k Z hZ c hn := by
    have hN := (h.new v hv a ha).1
    by_cases hk : ∃ w ∈ S', s w = k
    · obtain ⟨w, hw, rfl⟩ := hk
      obtain rfl : T w = Z := Option.some_inj.1 ((h.slot' w hw).symm.trans hZ)
      by_cases hc : l w c ∈ S'
      · rcases h.eq_of_new v hv a ha w hw c hc hn with ⟨rfl, rfl⟩ | ⟨rfl, e⟩
        exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, e⟩]
      · have := h.name_lt hT hf hc
        omega
    · push Not at hk
      have := hf.lt k Z (h.rest' k Z hZ hk).1 c
      omega

/-- **An exchange of tetrahedra** does not change the glued space. -/
theorem nonempty_homeomorph : Nonempty (space f ≃ₜ space f') :=
  (h.isPart hT hf).nonempty_homeomorph (h.isPart' hT hf) hT h.mem_iff h.nonempty h.nonempty'

theorem isNamed : IsNamed f' N' := by
  -- the face of `f` behind a face of `f'` with an old name
  have hτ : ∀ p : ℕ × Fin 4, ∃ q : ℕ × Fin 4, ((∀ v ∈ S, s v ≠ p.1) → q = p) ∧
      ∀ u ∈ S, s u = p.1 → ∀ c, l (l u p.2) c = u → q = (s (l u p.2), c) := fun p => by
    by_cases hp : ∃ u ∈ S, s u = p.1
    · obtain ⟨u, hu, e⟩ := hp
      obtain ⟨b, hb⟩ := hT.exists_apply_eq (hT.ne u p.2).symm
      refine ⟨(s (l u p.2), b), fun hn => absurd e (hn u hu), fun u' hu' e' c hc => ?_⟩
      obtain rfl := h.injOn hu' hu (e'.trans e.symm)
      rw [hT.injective _ (hb.trans hc.symm)]
    · push Not at hp
      exact ⟨p, fun _ => rfl, fun u hu e => absurd e (hp u hu)⟩
  choose τ hτ₀ hτ₁ using hτ
  have hback : ∀ k, ∀ Z ∈ f' k, ∀ c, Z.name c < N →
      ∃ i, ∃ X ∈ f i, ∃ a, X.name a = Z.name c ∧ τ (i, a) = (k, c) := by
    intro k Z hZ c hc
    by_cases hk : ∃ w ∈ S', s w = k
    · obtain ⟨w, hw, rfl⟩ := hk
      obtain rfl : T w = Z := Option.some_inj.1 ((h.slot' w hw).symm.trans hZ)
      have hu : l w c ∈ S := by
        rw [h.mem_iff]
        intro hu
        have := (h.new w hw c hu).1
        omega
      obtain ⟨b, hb⟩ := hT.exists_apply_eq (hT.ne w c).symm
      refine ⟨_, _, h.slot _ hu, b, (hT.name_eq w _ c b rfl hb).symm, ?_⟩
      have := hτ₁ (s (l w c), b) _ hu rfl c (by rw [hb])
      rwa [hb] at this
    · push Not at hk
      obtain ⟨hf', hk'⟩ := h.rest' k Z hZ hk
      exact ⟨k, Z, hf', c, rfl, hτ₀ _ hk'⟩
  have hnew : ∀ k, ∀ Z ∈ f' k, ∀ c, N ≤ Z.name c → ∃ w ∈ S', s w = k ∧ T w = Z ∧ l w c ∈ S' := by
    intro k Z hZ c hc
    by_cases hk : ∃ w ∈ S', s w = k
    · obtain ⟨w, hw, rfl⟩ := hk
      obtain rfl : T w = Z := Option.some_inj.1 ((h.slot' w hw).symm.trans hZ)
      refine ⟨w, hw, rfl, rfl, ?_⟩
      by_contra hu
      have := h.name_lt hT hf hu
      omega
    · push Not at hk
      have := hf.lt k Z (h.rest' k Z hZ hk).1 c
      omega
  refine ⟨fun i X hX a => ?_, fun i X hX a => ?_, fun i X hX a j Y hY b k Z hZ c e e' => ?_⟩
  · by_cases hi : ∃ w ∈ S', s w = i
    · obtain ⟨w, hw, rfl⟩ := hi
      obtain rfl : T w = X := Option.some_inj.1 ((h.slot' w hw).symm.trans hX)
      exact hT.last w a
    · push Not at hi
      exact hf.last i X (h.rest' i X hX hi).1 a
  · by_contra hlt
    have hle := h.le
    obtain ⟨w, hw, -, rfl, hu⟩ := hnew i X hX a (by omega)
    exact hlt (h.new w hw a hu).2
  · by_cases hN : X.name a < N
    · obtain ⟨i', X', hX', a', ea, ta⟩ := hback i X hX a hN
      obtain ⟨j', Y', hY', b', eb, tb⟩ := hback j Y hY b (e ▸ hN)
      obtain ⟨k', Z', hZ', c', ec, tc⟩ := hback k Z hZ c (e' ▸ hN)
      rcases hf.twice i' X' hX' a' j' Y' hY' b' k' Z' hZ' c' (ea.trans (e.trans eb.symm))
        (ea.trans (e'.trans ec.symm)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (Prod.ext_iff.1 (ta.symm.trans tb))
      · exact .inr (.inl (Prod.ext_iff.1 (ta.symm.trans tc)))
      · exact .inr (.inr (Prod.ext_iff.1 (tb.symm.trans tc)))
    · rw [not_lt] at hN
      obtain ⟨v, hv, rfl, rfl, hva⟩ := hnew i X hX a hN
      obtain ⟨w, hw, rfl, rfl, hwb⟩ := hnew j Y hY b (e ▸ hN)
      obtain ⟨u, hu, rfl, rfl, huc⟩ := hnew k Z hZ c (e' ▸ hN)
      rcases h.eq_of_new v hv a hva w hw b hwb e.symm with ⟨rfl, rfl⟩ | ⟨rfl, h1⟩
      · exact .inl ⟨rfl, rfl⟩
      rcases h.eq_of_new v hv a hva u hu c huc e'.symm with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, hT.injective _ (h1.trans h2.symm)⟩)

end IsExchange

/-- The vertices of the tetrahedron opposite `v`: the corner `v`, if there is one, is the last
vertex. -/
def vertex (v : Fin 5) (t : Fin 4) : Fin 5 := if t.castSucc = v then 4 else t.castSucc

theorem isFourSimplex_of_faces {R : Fin 5 → Equiv.Perm (Fin 4)}
    (hlast : ∀ v a, (T v).order a 3 = a)
    (hfour : ∀ v : Fin 4, (T v.castSucc).name (R v.castSucc v) = (T 4).name (R 4 v) ∧
      (R v.castSucc)⁻¹ * (T v.castSucc).order (R v.castSucc v) = (R 4)⁻¹ * (T 4).order (R 4 v))
    (hswap : ∀ v w : Fin 4, v < w →
      (T w.castSucc).name (R w.castSucc v) = (T v.castSucc).name (R v.castSucc w) ∧
      (R w.castSucc)⁻¹ * (T w.castSucc).order (R w.castSucc v) =
        Equiv.swap v w * ((R v.castSucc)⁻¹ * (T v.castSucc).order (R v.castSucc w))) :
    IsFourSimplex T fun v b => vertex v ((R v)⁻¹ b) := by
  have hinj : ∀ v a b, vertex v a = vertex v b → a = b := by decide
  have hne : ∀ v a, vertex v a ≠ v := by decide
  have h4 : ∀ v a : Fin 4, a ≠ v → vertex v.castSucc a = vertex 4 a := by decide
  have h4' : ∀ v a : Fin 4, (vertex v.castSucc a = 4 → a = v) ∧
      (vertex 4 a = v.castSucc → a = v) := by decide
  have hsw : ∀ v w a : Fin 4, v ≠ w → a ≠ w →
      vertex v.castSucc a = vertex w.castSucc (Equiv.swap v w a) := by decide
  have hsw' : ∀ v w a : Fin 4, vertex v.castSucc a = w.castSucc → a = w := by decide
  have hi : ∀ (f : Equiv.Perm (Fin 4)) x, f (f⁻¹ x) = x := fun f x => f.apply_symm_apply x
  have hx : ∀ v a t, t ≠ 3 → (R v)⁻¹ ((T v).order (R v a) t) ≠ a := fun v a t ht e => by
    have e' : (T v).order (R v a) t = R v a := (hi (R v) _).symm.trans (congrArg _ e)
    exact ht (((T v).order (R v a)).injective (e'.trans (hlast v _).symm))
  -- two faces in normal position
  have key : ∀ v w a b, vertex v a = w → vertex w b = v →
      (T v).name (R v a) = (T w).name (R w b) ∧ ∀ t, t ≠ 3 →
        vertex v ((R v)⁻¹ ((T v).order (R v a) t)) =
          vertex w ((R w)⁻¹ ((T w).order (R w b) t)) := by
    intro v w
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => exact fun a b ha => absurd ha (hne _ _)
      | cast w =>
        intro a b ha hb
        obtain rfl := (h4' w a).2 ha
        obtain rfl := (h4' a b).1 hb
        exact ⟨(hfour b).1.symm, fun t ht => by
          have := Equiv.congr_fun (hfour b).2 t
          simp only [Equiv.Perm.mul_apply] at this
          rw [h4 b _ (hx _ b t ht), this]
          rfl⟩
    | cast v =>
      induction w using Fin.lastCases with
      | last =>
        intro a b ha hb
        obtain rfl := (h4' v a).1 ha
        obtain rfl := (h4' a b).2 hb
        exact ⟨(hfour b).1, fun t ht => by
          have := Equiv.congr_fun (hfour b).2 t
          simp only [Equiv.Perm.mul_apply] at this
          rw [h4 b _ (hx _ b t ht), this]
          rfl⟩
      | cast w =>
        intro a b ha hb
        obtain rfl := hsw' v w a ha
        obtain rfl := hsw' a v b hb
        have hab : b ≠ a := fun e => hne _ _ (e ▸ ha)
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · obtain ⟨h1, h2⟩ := hswap b a hlt
          refine ⟨h1.symm, fun t ht => ?_⟩
          have := Equiv.congr_fun h2 t
          simp only [Equiv.Perm.mul_apply] at this
          rw [this, ← hsw b a _ hab (hx _ a t ht)]
        · obtain ⟨h1, h2⟩ := hswap a b hlt
          refine ⟨h1, fun t ht => ?_⟩
          have := Equiv.congr_fun h2 t
          simp only [Equiv.Perm.mul_apply] at this
          rw [this, ← hsw a b _ hab.symm (hx _ b t ht)]
  have hk : ∀ v w a b, vertex v ((R v)⁻¹ a) = w → vertex w ((R w)⁻¹ b) = v → _ :=
    fun v w a b ha hb => key v w _ _ ha hb
  simp only [hi] at hk
  exact ⟨fun v a b e => (R v)⁻¹.injective (hinj v _ _ e), fun v b => hne v _, hlast,
    fun v w a b ha hb => (hk v w a b ha hb).1, fun v w a b ha hb => (hk v w a b ha hb).2⟩

end FurtherProofs.HaydenSundberg.NamedTetra

end
