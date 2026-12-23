/-
Exchange of two strings that are given as tensor networks.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PassTensor
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringTensor

/-!
# Two strings on one surface

Two strings on disjoint curves of one surface are given as networks of tensors. Where both pass a
vertex, their tensors exchange by the exchanges on the edges that both run along, and these are
inverse to each other at the two ends of an edge. So the two orders of the strings agree, up to
exchanges on edges where both strings end.

## Main definitions

* `FurtherTheorems.WalkerWang.PassesOnce`, `FurtherTheorems.WalkerWang.IsTrack`,
  `FurtherTheorems.WalkerWang.track`: the points at the ends of the edges that a string runs along.
* `FurtherTheorems.WalkerWang.trackExchange`: the exchanges of two strings at these ends.
* `FurtherTheorems.WalkerWang.IsPass`: a string that passes a vertex.

## Main results

* `FurtherTheorems.WalkerWang.tensorNetwork_eq_of_trackExchange`: networks that differ by exchanges.
* `FurtherTheorems.WalkerWang.IsPass.mulTensor_eq`: the exchange at a vertex that both strings pass.
* `FurtherTheorems.WalkerWang.commute_tensorNetwork`: strings without common ends commute.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang HigherFusion.WalkerWang

universe u

section Track

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The points at which a string passes the ends of edges, at most one at each end. In `(entry, x)`
the string leaves the edge for the vertex at `x` if `entry` holds, and comes from the vertex
otherwise. -/
structure PassesOnce (P : Set (Bool × Γ.SidePoint mid corner)) : Prop where
  side : ∀ p ∈ P, p.2.2.1 = false
  unique : ∀ p ∈ P, ∀ p' ∈ P, p.2.1 = p'.2.1 → p = p'

/-- The track of a string on the edges that it runs along: opposite points at both ends of each of
these edges. -/
structure IsTrack (P : Set (Bool × Γ.SidePoint mid corner)) : Prop extends PassesOnce P where
  joinPoint_mem : ∀ p ∈ P, (!p.1, joinPoint p.2) ∈ P

/-- The track of a string that enters hexagons at the points of `A`. -/
def track (A : Set (Γ.SidePoint mid corner)) : Set (Bool × Γ.SidePoint mid corner) :=
  {p | p.2.2.1 = false ∧ (bif p.1 then p.2 else joinPoint p.2) ∈ A}

omit [DecidableEq D] in
/-- A string that runs along no edge twice has a track. -/
theorem isTrack_track {A : Set (Γ.SidePoint mid corner)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) :
    IsTrack (track A) := by
  refine ⟨⟨fun p hp => hp.1, fun p hp p' hp' h => ?_⟩,
    fun p hp => ⟨(joinPoint_side _).trans hp.1, ?_⟩⟩
  · obtain ⟨e, x⟩ := p
    obtain ⟨e', x'⟩ := p'
    obtain ⟨hx, h1⟩ := hp
    obtain ⟨hx', h1'⟩ := hp'
    dsimp only at hx hx' h h1 h1'
    have hs : ∀ (e : Bool) (x : Γ.SidePoint mid corner), x.2.1 = false →
        (bif e then x else joinPoint x).2.1 = false ∧
          (bif e then x else joinPoint x).1 = bif e then x.1 else Γ.flip x.1 := by
      rintro (_ | _) x hx
      exacts [⟨(joinPoint_side _).trans hx, joinPoint_dart_of_mid hx⟩, ⟨hx, rfl⟩]
    have heq := hA _ h1 _ h1' (hs e x hx).1 (hs e' x' hx').1 (by
      rw [(hs e x hx).2, (hs e' x' hx').2, h]
      cases e <;> cases e' <;> simp [Γ.edge_flip_apply])
    have hd := congrArg Sigma.fst heq
    rw [(hs e x hx).2, (hs e' x' hx').2, h] at hd
    cases e <;> cases e'
    · exact Prod.ext rfl (by simpa [joinPoint_joinPoint] using congrArg joinPoint heq)
    · exact absurd hd (Γ.flip_ne _)
    · exact absurd hd.symm (Γ.flip_ne _)
    · exact Prod.ext rfl heq
  · obtain ⟨_ | _, x⟩ := p
    · exact hp.2
    · exact (joinPoint_joinPoint x).symm ▸ hp.2

end Track

section Network

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {mid : E → Bool → ℕ} {corner : D → ℕ}
  (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

open scoped Classical in
/-- The exchanges of a string `s` with the track `P` and a string `t` with the track `P'`, at the
ends of the edges that both run along. -/
noncomputable def trackExchange (s t : M) (P P' : Set (Bool × Γ.SidePoint mid corner)) (d : D)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  if h : ∃ p : (Bool × Γ.SidePoint mid corner) × (Bool × Γ.SidePoint mid corner),
      p.1 ∈ P ∧ p.2 ∈ P' ∧ p.1.2.1 = d ∧ p.2.2.1 = d then
    pointExchange B b s t h.choose.1.1 h.choose.2.1 h.choose.1.2 h.choose.2.2 y z
  else 0

variable {b} {s t : M} {P P' : Set (Bool × Γ.SidePoint mid corner)}

/-- The exchange at the end of an edge that both strings run along. -/
theorem trackExchange_eq (hP : PassesOnce P) (hP' : PassesOnce P')
    {p p' : Bool × Γ.SidePoint mid corner} (hp : p ∈ P) (hp' : p' ∈ P')
    (h : p'.2.1 = p.2.1) (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    trackExchange B b s t P P' p.2.1 y z = pointExchange B b s t p.1 p'.1 p.2 p'.2 y z := by
  have hex : ∃ q : (Bool × Γ.SidePoint mid corner) × (Bool × Γ.SidePoint mid corner),
      q.1 ∈ P ∧ q.2 ∈ P' ∧ q.1.2.1 = p.2.1 ∧ q.2.2.1 = p.2.1 := ⟨(p, p'), hp, hp', rfl, h⟩
  rw [trackExchange, dif_pos hex]
  obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec
  rw [hP.unique _ h1 _ hp h3, hP'.unique _ h2 _ hp' (h4.trans h.symm)]

variable (hP : IsTrack P) (hP' : IsTrack P')
include hP hP'

/-- **The exchanges at the two ends of an edge are inverse to each other.** -/
theorem sum_trackExchange_mul (hne : ∀ p ∈ P, ∀ p' ∈ P', p.2 ≠ p'.2) (d : D)
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : open scoped Classical in
    ∑ z, trackExchange B b s t P P' d y z * trackExchange B b s t P P' (Γ.flip d) y' z =
      if y = y' then (if ∃ p ∈ P, ∃ p' ∈ P', p.2.1 = d ∧ p'.2.1 = d ∧ y.1.1 = t ∧ y.2.1 = s ∧
        junctionOld (runsAlong Γ b p'.1 d) y.1 = junctionNew (runsAlong Γ b p.1 d) y.2 then 1
        else 0) else 0 := by
  classical
  by_cases hex : ∃ p ∈ P, ∃ p' ∈ P', p.2.1 = d ∧ p'.2.1 = d
  · obtain ⟨p, hp, p', hp', rfl, h⟩ := hex
    have hf := joinPoint_dart_of_mid (hP.side p hp)
    have hf' := joinPoint_dart_of_mid (hP'.side p' hp')
    have h1 := fun y z => trackExchange_eq B (b := b) (s := s) (t := t) hP.1 hP'.1 hp hp' h y z
    have h2 := fun y z => trackExchange_eq B (b := b) (s := s) (t := t) hP.1 hP'.1
      (hP.joinPoint_mem p hp) (hP'.joinPoint_mem p' hp') (by dsimp only; rw [hf, hf', h]) y z
    dsimp only at h2
    rw [hf] at h2
    simp only [h1, h2]
    rw [sum_pointExchange_mul B b s t p.1 p'.1 (hP.side p hp) (hP'.side p' hp') h.symm
      (hne p hp p' hp')]
    refine if_congr Iff.rfl (if_congr ?_ rfl rfl) rfl
    rw [h]
    constructor
    · exact fun hy => ⟨p, hp, p', hp', rfl, h, hy⟩
    · rintro ⟨q, hq, q', hq', e, e', hy⟩
      rwa [hP.unique q hq p hp e, hP'.unique q' hq' p' hp' (e'.trans h.symm)] at hy
  · have h0 : ∀ y z, trackExchange B b s t P P' d y z = 0 := fun y z =>
      dif_neg fun ⟨p, h1, h2, h3, h4⟩ => hex ⟨p.1, h1, p.2, h2, h3, h4⟩
    simp only [h0, zero_mul, Finset.sum_const_zero]
    symm
    rw [ite_eq_right_iff]
    intro _
    exact if_neg fun ⟨p, h1, p', h2, h3, h4, _⟩ => hex ⟨p, h1, p', h2, h3, h4⟩

omit hP' in
/-- The ends of an edge see the same sense of a string. -/
theorem runsAlong_eq_of_edge_eq {p p' : Bool × Γ.SidePoint mid corner} (hp : p ∈ P) (hp' : p' ∈ P)
    (h : Γ.edge p.2.1 = Γ.edge p'.2.1) :
    runsAlong Γ b p.1 p.2.1 = runsAlong Γ b p'.1 p'.2.1 := by
  rcases (Γ.edge_eq_iff _ _).1 h with h | h
  · rw [hP.unique p hp p' hp' h.symm]
  · have hf := joinPoint_dart_of_mid (hP.side p hp)
    rw [hP.unique p' hp' _ (hP.joinPoint_mem p hp) (h.trans hf.symm)]
    dsimp only
    rw [hf, runsAlong_flip]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Two networks of pairs of junctions agree when their tensors differ by the exchanges of two
strings on the edges that both run along. One end of each edge must show that a pair of junctions
there is one of these strings. -/
theorem tensorNetwork_eq_of_trackExchange (hne : ∀ p ∈ P, ∀ p' ∈ P', p.2 ≠ p'.2)
    {τ₁ τ₂ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) → ℂ}
    (hτ₂ : ∀ e, ∃ d, Γ.edge d = e ∧ ∀ ℓ' ℓ g, τ₂ (Γ.vert d) ℓ' ℓ g ≠ 0 → ∀ k j,
      g ⟨d, rfl⟩ = (some k, some j) → ∃ p ∈ P, ∃ p' ∈ P', p.2.1 = d ∧ p'.2.1 = d ∧
        k.1 = t ∧ j.1 = s ∧
          junctionOld (runsAlong Γ b p'.1 d) k = junctionNew (runsAlong Γ b p.1 d) j)
    (hτ : ∀ v ℓ' ℓ Z, τ₁ v ℓ' ℓ Z = ∑ Y, τ₂ v ℓ' ℓ Y *
      ∏ d, exchangeSlot Γ Finset.univ (trackExchange B b s t P P') d.1 (Y d) (Z d)) :
    tensorNetwork Γ b τ₁ = tensorNetwork Γ b τ₂ := by
  classical
  refine tensorNetwork_eq_of_gauge (exchangeSlot Γ Finset.univ (trackExchange B b s t P P'))
    (fun e y => match y with
      | (some k, some j) => if e ∈ Finset.univ then
          if ∃ p ∈ P, ∃ p' ∈ P', p.2.1 = b.1 e ∧ p'.2.1 = b.1 e ∧ k.1 = t ∧ j.1 = s ∧
            junctionOld (runsAlong Γ b p'.1 (b.1 e)) k =
              junctionNew (runsAlong Γ b p.1 (b.1 e)) j then 1 else 0 else 0
      | _ => 1) (fun e y y' => ?_) (fun c' c g hg e => ?_) hτ
  · exact sum_exchangeSlot_mul (b.2.1 e) ((Γ.edge_flip_apply _).trans (b.2.1 e))
      (fun _ y y' => sum_trackExchange_mul B hP hP' hne (b.1 e) y y') y y'
  · rcases hge : g e with ⟨_ | k, _ | j⟩
    case some.some =>
      dsimp only
      rw [if_pos (Finset.mem_univ _), if_pos]
      obtain ⟨d, rfl, hd⟩ := hτ₂ e
      obtain ⟨p, hp, p', hp', hpd, hpd', hk, hj, h⟩ := hd _ _ _
        (Finset.prod_ne_zero_iff.1 hg (Γ.vert d) (Finset.mem_univ _)) k j hge
      rcases (Γ.edge_eq_iff d _).1 (b.2.1 (Γ.edge d)).symm with hb | hb
      · exact ⟨p, hp, p', hp', hpd.trans hb.symm, hpd'.trans hb.symm, hk, hj, hb.symm ▸ h⟩
      · have hf := joinPoint_dart_of_mid (hP.side p hp)
        have hf' := joinPoint_dart_of_mid (hP'.side p' hp')
        refine ⟨_, hP.joinPoint_mem p hp, _, hP'.joinPoint_mem p' hp', ?_, ?_, hk, hj, ?_⟩
        · rw [hb]
          exact hf.trans (congrArg Γ.flip hpd)
        · rw [hb]
          exact hf'.trans (congrArg Γ.flip hpd')
        · rw [hb, runsAlong_flip, runsAlong_flip]
          exact h
    all_goals rfl

end Network

section Pass

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {Q : Type*} {K : PlaquetteCurves Γ Q}

variable (b) in
/-- A string `s` with the track `P` and the tensor `τ` at the vertex `v` passes this vertex in the
visit that comes in at `x`. -/
structure IsPass (B : T.Braiding) (P : Set (Bool × Γ.SidePoint K.mid K.corner)) (s : M) (v : V)
    (τ : T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ)
    (x : Γ.SidePoint K.mid K.corner) : Prop where
  entry_mem : (true, x) ∈ P
  exit_mem : (false, K.exitPoint x) ∈ P
  exit_ne : (K.exitPoint x).1 ≠ x.1
  vert_eq : Γ.vert x.1 = v
  tensor_eq : τ = passTensor b (K.visitMatrix T B b s x) x.1 (K.exitPoint x).1 v

variable {s t : M}

/-- The labels at a junction of a string at a vertex that it passes. -/
theorem IsPass.labels {B : T.Braiding} {P : Set (Bool × Γ.SidePoint K.mid K.corner)}
    (hP : PassesOnce P) {v : V} {τ : T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ}
    {x : Γ.SidePoint K.mid K.corner} (h : IsPass b B P s v τ x) {ℓ' ℓ : T.LocalConfig Γ v}
    {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)} (hτ : τ ℓ' ℓ g ≠ 0)
    {d : {d // Γ.vert d = v}} {j : Σ a b c, T.V a b c} (hd : g d = some j) :
    j.1 = s ∧ ∃ p ∈ P, p.2.1 = d.1 ∧ ℓ.1 d = junctionOld (runsAlong Γ b p.1 d.1) j ∧
      ℓ'.1 d = junctionNew (runsAlong Γ b p.1 d.1) j := by
  obtain ⟨h₁, h₂, hz, rfl, rfl⟩ := h
  have hx := hP.side _ h₁
  obtain ⟨y', y, j', j, rfl, rfl, hg, hN⟩ := exists_of_passTensor_ne_zero hτ
  have hk := (hg d).symm.trans hd
  obtain ⟨h1, h2, h3⟩ := labels_of_visitMatrix_ne_zero hx hz hN hk
  refine ⟨h1, ?_⟩
  rcases dart_eq_of_isSome_passBond (Option.isSome_of_eq_some hk) with ha | ha
  · rw [decide_eq_true ha] at h2 h3
    exact ⟨_, h₁, ha.symm, h2, h3⟩
  · rw [decide_eq_false fun h => hz (ha.symm.trans h)] at h2 h3
    exact ⟨_, h₂, ha.symm, h2, h3⟩

/-- The labels at two junctions in a product of two strings at a vertex that both pass. -/
theorem IsPass.labels_mulTensor {B : T.Braiding} {P P' : Set (Bool × Γ.SidePoint K.mid K.corner)}
    (hP : PassesOnce P) (hP' : PassesOnce P')
    {τ σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ} {v : V}
    {x x' : Γ.SidePoint K.mid K.corner} (h : IsPass b B P s v (τ v) x)
    (h' : IsPass b B P' t v (σ v) x') {ℓ' ℓ : T.LocalConfig Γ v}
    {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)}
    (hg : mulTensor Γ σ τ v ℓ' ℓ g ≠ 0) {d : {d // Γ.vert d = v}} {k j : Σ a b c, T.V a b c}
    (hd : g d = (some k, some j)) :
    ∃ p ∈ P, ∃ p' ∈ P', p.2.1 = d.1 ∧ p'.2.1 = d.1 ∧ k.1 = t ∧ j.1 = s ∧
      junctionOld (runsAlong Γ b p'.1 d.1) k = junctionNew (runsAlong Γ b p.1 d.1) j := by
  rw [mulTensor] at hg
  obtain ⟨ℓ'', -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨hk, p', hp', h1', h2', -⟩ := h'.labels hP' (left_ne_zero_of_mul hg)
    (d := d) (j := k) (by rw [hd])
  obtain ⟨hj, p, hp, h1, -, h2⟩ := h.labels hP (right_ne_zero_of_mul hg)
    (d := d) (j := j) (by rw [hd])
  exact ⟨p, hp, p', hp', h1, h1', hk, hj, h2'.symm.trans h2⟩

variable [DecidableEq E] [Fintype V] [Fintype E]

/-- **At a vertex that two strings pass they exchange** by the exchanges on the edges that both run
along. -/
theorem IsPass.mulTensor_eq {B : T.Braiding}
    {P P' : Set (Bool × Γ.SidePoint K.mid K.corner)} (hP : PassesOnce P) (hP' : PassesOnce P')
    (hne : ∀ p ∈ P, ∀ p' ∈ P', p.2 ≠ p'.2)
    {τ σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ} {v : V}
    {x x' : Γ.SidePoint K.mid K.corner} (h : IsPass b B P s v (τ v) x)
    (h' : IsPass b B P' t v (σ v) x') (ℓ'' ℓ : T.LocalConfig Γ v)
    (Z : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ τ σ v ℓ'' ℓ Z = ∑ Y, mulTensor Γ σ τ v ℓ'' ℓ Y *
      ∏ d, exchangeSlot Γ Finset.univ (trackExchange B b s t P P') d.1 (Y d) (Z d) := by
  obtain ⟨h₁, h₂, hz, rfl, hτ⟩ := h
  obtain ⟨h₁', h₂', hz', hv', hσ⟩ := h'
  have hx := hP.side _ h₁
  have hx' := hP'.side _ h₁'
  have h := fun ℓ'' ℓ Z => mulTensor_passTensor_eq_exchange (b := b) K.trivalent
    (N := K.visitMatrix T B b s x) (N' := K.visitMatrix T B b t x') (S := Finset.univ)
    (X := trackExchange B b s t P P') rfl (K.vert_exitPoint hx) hz hv'
    ((K.vert_exitPoint hx').trans hv') hz' (fun y'' y j' j k' k => ?_) ℓ'' ℓ Z
  · simp only [mulTensor, ← hτ, ← hσ] at h ⊢
    exact h ℓ'' ℓ Z
  · refine (sum_visitMatrix_mul_eq_visitExchange B s t hx hx' hv' hz hz'
      (hne _ h₁ _ h₁').symm (hne _ h₂ _ h₁').symm y'' y j' j k' k).trans ?_
    refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => congrArg _
        (Finset.prod_congr rfl fun d _ => exchangeSlot_eq_exchangeSlot (fun h1 h2 => ?_) _)
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    have key : ∀ {P : Set (Bool × Γ.SidePoint K.mid K.corner)} {x : Γ.SidePoint K.mid K.corner},
        (true, x) ∈ P → (false, K.exitPoint x) ∈ P → d.1 = x.1 ∨ d.1 = (K.exitPoint x).1 →
        (decide (d.1 = x.1), if d.1 = x.1 then x else K.exitPoint x) ∈ P ∧
          (if d.1 = x.1 then x else K.exitPoint x).1 = d.1 := by
      intro P x h h' hd
      by_cases hdx : d.1 = x.1
      · rw [if_pos hdx, decide_eq_true hdx]
        exact ⟨h, hdx.symm⟩
      · rw [if_neg hdx, decide_eq_false hdx]
        exact ⟨h', (hd.resolve_left hdx).symm⟩
    obtain ⟨hp, hd⟩ := key h₁ h₂ (dart_eq_of_isSome_passBond h2)
    obtain ⟨hp', hd'⟩ := key h₁' h₂' (dart_eq_of_isSome_passBond h1)
    funext y z
    have h := trackExchange_eq B (b := b) (s := s) (t := t) hP hP' hp hp' (hd'.trans hd.symm) y z
    dsimp only at h
    rw [hd] at h
    exact h.symm

/-- **Two strings commute** if at every vertex one of them is absent or both pass. -/
theorem commute_tensorNetwork {B : T.Braiding}
    {P P' : Set (Bool × Γ.SidePoint K.mid K.corner)} (hP : IsTrack P) (hP' : IsTrack P')
    (hne : ∀ p ∈ P, ∀ p' ∈ P', p.2 ≠ p'.2)
    {τ σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ}
    (hτ : DeterminesLabels Γ b τ) (hσ : DeterminesLabels Γ b σ)
    (h : ∀ v, (∀ ℓ' ℓ g, τ v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0) ∨
      (∀ ℓ' ℓ g, σ v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0) ∨
      ∃ x x', IsPass b B P s v (τ v) x ∧ IsPass b B P' t v (σ v) x') :
    Commute (tensorNetwork Γ b τ) (tensorNetwork Γ b σ) := by
  rw [Commute, SemiconjBy, tensorNetwork_mul T.dual_dual hσ, tensorNetwork_mul T.dual_dual hτ]
  refine tensorNetwork_eq_of_trackExchange (s := s) (t := t) B hP hP' hne
    (fun e => ⟨b.1 e, b.2.1 e, fun ℓ' ℓ g hg k j hd => ?_⟩) fun v ℓ' ℓ Z => ?_
  · rcases h (Γ.vert (b.1 e)) with h | h | ⟨x, x', h, h'⟩
    · rw [mulTensor_of_right h] at hg
      have := (ite_ne_right_iff.1 hg).1 ⟨b.1 e, rfl⟩
      simp [hd] at this
    · rw [mulTensor_of_left h] at hg
      have := (ite_ne_right_iff.1 hg).1 ⟨b.1 e, rfl⟩
      simp [hd] at this
    · exact h.labels_mulTensor hP.1 hP'.1 h' hg hd
  · rcases h v with h | h | ⟨x, x', h, h'⟩
    · simp only [mulTensor_of_left h, mulTensor_of_right h]
      exact (sum_mul_prod_exchangeSlot_left _ _ _ Z).symm
    · simp only [mulTensor_of_left h, mulTensor_of_right h]
      exact (sum_mul_prod_exchangeSlot_right _ _ _ Z).symm
    · exact h.mulTensor_eq hP.1 hP'.1 hne h' ℓ' ℓ Z

end Pass

end FurtherTheorems.WalkerWang
