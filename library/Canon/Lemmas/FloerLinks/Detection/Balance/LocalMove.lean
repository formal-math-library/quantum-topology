/-
Lemmas only: a sampled chain whose squares change near some vertices stays sampled.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinalSectors
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# Local changes

A sampled chain stays sampled when its squares change only among those with all vertices in a set
`W` off the curve (`FloerLinks.Detection.IsSampledChain.of_local`), if the new squares are
right at the vertices of `W` and reach is kept: the squares there fall into parts, tongues pass
there only inside a part or out of one of them, and the new squares of a part, and from that one of
every part, are linked by passes.  Exactness is a hypothesis there.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsExposed IsAcuteAt)

variable {X X' : Finset Square} {τ τ' : Square → ℤˣ} {v : Vertex}
  {lev lev' : Square → ℕ} {lo hi : Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- The squares of a finite set as a family. -/
theorem mem_range_val {s : Square} : s ∈ Set.range (Subtype.val : X → Square) ↔ s ∈ X := by
  simp

/-- Squares that agree round a vertex bound the same sectors there. -/
theorem sameSector_iff_of_same
    (hsame : ∀ o p, octantFace v o p ∈ X' ↔ octantFace v o p ∈ X) (a b : Lattice.Octant) :
    SameSector (Set.range (Subtype.val : X' → Square)) v a b ↔
      SameSector (Set.range (Subtype.val : X → Square)) v a b := by
  constructor <;> refine ReflTransGen.mono (fun c d hcd => ?_) a b <;>
    obtain ⟨p, hp, rfl⟩ := hcd <;>
    refine ⟨p, fun he => hp ?_, rfl⟩ <;>
    simp only [IsExposed, mem_range_val, hsame c p] at he ⊢ <;> exact he

/-- Squares that agree round a vertex see the same signs there. -/
theorem seesOneSign_iff_of_same
    (hsame : ∀ o p, (octantFace v o p ∈ X' ↔ octantFace v o p ∈ X) ∧
      (octantFace v o p ∈ X → τ' (octantFace v o p) = τ (octantFace v o p)))
    (o : Lattice.Octant) :
    SeesOneSign (Subtype.val : X' → Square) (fun t => τ' t.1) v o ↔
      SeesOneSign (Subtype.val : X → Square) (fun t => τ t.1) v o := by
  have hstep := sameSector_iff_of_same (fun o p => (hsame o p).1)
  constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨b, fun o' p s hs e => ?_⟩
  · have hX : octantFace v o' p ∈ X := e ▸ s.2
    have := hb o' p ⟨_, (hsame o' p).1.2 hX⟩ ((hstep o o').2 hs) rfl
    simp only [(hsame o' p).2 hX] at this
    simp only [e]
    exact this
  · have hX : octantFace v o' p ∈ X := (hsame o' p).1.1 (e ▸ s.2)
    have := hb o' p ⟨_, hX⟩ ((hstep o o').1 hs) rfl
    simp only at this ⊢
    rw [e, (hsame o' p).2 hX]
    exact this

/-- Squares that agree round a vertex have the same sole free ones there. -/
theorem IsSoleFreeAt.of_same
    (hsame : ∀ o p, (octantFace v o p ∈ X' ↔ octantFace v o p ∈ X) ∧
      (octantFace v o p ∈ X → τ' (octantFace v o p) = τ (octantFace v o p)))
    {t : X} {t' : X'} (e : t'.1 = t.1)
    (h : IsSoleFreeAt (Subtype.val : X → Square) (fun t => τ t.1) t v) :
    IsSoleFreeAt (Subtype.val : X' → Square) (fun t => τ' t.1) t' v := by
  obtain ⟨o, p, hr, h₁, h₂, h₃⟩ := h
  refine ⟨o, p, e.trans hr, (seesOneSign_iff_of_same hsame o).2 h₁,
    (seesOneSign_iff_of_same hsame _).2 h₂, fun o' ho' => ?_⟩
  have hsector := sameSector_iff_of_same (fun a q => (hsame a q).1)
  rcases h₃ o' ((seesOneSign_iff_of_same hsame o').1 ho') with hs | hs
  exacts [.inl ((hsector _ _).2 hs), .inr ((hsector _ _).2 hs)]

/-- The ends of an edge of a square are vertices of it. -/
theorem mem_squareVertices_of_boundary {s : Square} {u v : Vertex} (h : s.boundary u v ≠ 0) :
    u ∈ squareVertices s ∧ v ∈ squareVertices s :=
  ⟨mem_squareVertices_of_boundary_ne_zero h,
    mem_squareVertices_of_boundary_ne_zero (by rwa [boundary_swap, neg_ne_zero])⟩

open Classical in
/-- **A local change keeps a chain sampled.**  Squares without all vertices in `W` are unchanged
and `W` is off the curve; at the vertices of `W` the new squares are acute, have free squares and
right edges.  A pass there between old squares stays in a part or leaves the part `top`, the new
squares off `W` keep their parts and those that meet `W` are linked by passes within their parts
and from `top`; exactness of the new chain is given. -/
theorem IsSampledChain.of_local {P : Type*}
    (h : IsSampledChain lo hi S next (Subtype.val : X → Square) (fun t => τ t.1) fun t => lev t.1)
    (W : Finset Vertex) (hWS : ∀ v ∈ W, v ∉ S)
    (hsame : ∀ s, ¬ squareVertices s ⊆ W →
      (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → τ' s = τ s ∧ lev' s = lev s))
    (hroom : ∀ v ∈ W, ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hacute : ∀ v ∈ W, IsAcuteAt (Set.range (Subtype.val : X' → Square)) v)
    (hfree : ∀ v ∈ W, ∀ t : X', v ∈ squareVertices t.1 →
      ∃ r, IsSoleFreeAt (Subtype.val : X' → Square) (fun t => τ' t.1) r v)
    (hpair : ∀ u ∈ W, ∀ (v : Vertex) (t : X'),
      edgeSign Subtype.val (fun t => τ' t.1) t u v ≠ 0 → ∃ r r' : X', lev' r.1 = lev' r'.1 ∧
        edgeSign Subtype.val (fun t => τ' t.1) r u v ≠ 0 ∧
        edgeSign Subtype.val (fun t => τ' t.1) r' u v =
          -edgeSign Subtype.val (fun t => τ' t.1) r u v ∧
        ∀ e, edgeSign Subtype.val (fun t => τ' t.1) e u v ≠ 0 → e ≠ r → e ≠ r' →
          max (lev' r.1) 1 < lev' e.1 ∧ ∀ e', edgeSign Subtype.val (fun t => τ' t.1) e' u v ≠ 0 →
            e' = r ∨ e' = r' ∨ e' = e)
    (top : P) (part part' : Square → P)
    (hpart : ∀ s ∈ X, ¬ squareVertices s ⊆ W → (∃ v ∈ W, v ∈ squareVertices s) →
      part' s = part s)
    (hpass : ∀ a b : X, ∀ u ∈ W, ∀ v, edgeSign Subtype.val (fun t => τ t.1) a u v ≠ 0 →
      edgeSign Subtype.val (fun t => τ t.1) b u v = -edgeSign Subtype.val (fun t => τ t.1) a u v →
      (∀ r : X, edgeSign Subtype.val (fun t => τ t.1) r u v =
        edgeSign Subtype.val (fun t => τ t.1) a u v → r = a) →
        part a.1 = part b.1 ∨ part a.1 = top)
    (hlink : ∀ t t' : X', (∃ v ∈ W, v ∈ squareVertices t.1) →
      (∃ v ∈ W, v ∈ squareVertices t'.1) → part' t.1 = part' t'.1 ∨ part' t.1 = top →
        ReflTransGen (TonguePasses S next (Subtype.val : X' → Square) fun t => τ' t.1) t t')
    (hold : ∃ s ∈ X, (∃ v ∈ W, v ∈ squareVertices s) ∧ part s = top)
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool, (∀ t : X', neg t.1 = t.1.negSide (ε * τ' t.1)) →
      ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range (Subtype.val : X' → Square)) neg A u
            fun s => s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range (Subtype.val : X' → Square)) neg A G fun _ => True) :
    IsSampledChain lo hi S next (Subtype.val : X' → Square) (fun t => τ' t.1)
      fun t => lev' t.1 := by
  -- squares with a vertex off `W` are old ones
  have hout : ∀ {s : Square} {v : Vertex}, v ∈ squareVertices s → v ∉ W →
      (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → τ' s = τ s ∧ lev' s = lev s) :=
    fun hv hW => hsame _ fun hsub => hW (hsub hv)
  -- edges with an end off `W` keep their squares
  have hedge : ∀ {u v : Vertex}, (u ∉ W ∨ v ∉ W) →
      (∀ t : X', edgeSign Subtype.val (fun t => τ' t.1) t u v ≠ 0 → ∃ r : X, r.1 = t.1 ∧
        edgeSign Subtype.val (fun t => τ t.1) r u v =
          edgeSign Subtype.val (fun t => τ' t.1) t u v ∧ lev r.1 = lev' t.1) ∧
      ∀ r : X, edgeSign Subtype.val (fun t => τ t.1) r u v ≠ 0 → ∃ t : X', t.1 = r.1 ∧
        edgeSign Subtype.val (fun t => τ' t.1) t u v =
          edgeSign Subtype.val (fun t => τ t.1) r u v ∧ lev' t.1 = lev r.1 := by
    intro u v huv
    have hs : ∀ s : Square, s.boundary u v ≠ 0 →
        (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → τ' s = τ s ∧ lev' s = lev s) := fun s hb => by
      rcases huv with hw | hw
      exacts [hout (mem_squareVertices_of_boundary hb).1 hw, hout (mem_squareVertices_of_boundary hb).2 hw]
    constructor <;> intro t ht <;> obtain ⟨hiff, heq⟩ := hs t.1 (right_ne_zero_of_mul ht)
    · have hX := hiff.1 t.2
      exact ⟨⟨t.1, hX⟩, rfl, by simp [edgeSign, (heq hX).1], (heq hX).2.symm⟩
    · exact ⟨⟨t.1, hiff.2 t.2⟩, rfl, by simp [edgeSign, (heq t.2).1], (heq t.2).2⟩
  have hcorner : ∀ v ∉ W, ∀ o p, (octantFace v o p ∈ X' ↔ octantFace v o p ∈ X) ∧
      (octantFace v o p ∈ X → τ' (octantFace v o p) = τ (octantFace v o p)) := fun v hv o p =>
    ⟨(hout (squareVertices_octantFace v o p) hv).1,
      fun hX => ((hout (squareVertices_octantFace v o p) hv).2 hX).1⟩
  refine
    { injective := Subtype.val_injective
      inner := fun t => ?_
      margin := fun t v hv o => ?_
      curve := h.curve
      boundary := fun u v => ?_
      acute := fun v => ?_
      knot := fun u v huv => ?_
      edges := fun u v t huv ht => ?_
      free := fun t v hv hS => ?_
      onCurve := fun v hS o p he => ?_
      reach := fun t => ?_
      exact := hexact }
  · by_cases hsub : squareVertices t.1 ⊆ W
    · intro up
      have hv : (t.1).base ∈ squareVertices t.1 := mem_squareVertices.2 (.inl rfl)
      obtain ⟨o, -, -, hcube⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) up
      rw [← hcube]
      exact hroom _ (hsub hv) o
    · exact h.inner ⟨t.1, (hsame _ hsub).1.1 t.2⟩
  · by_cases hW : v ∈ W
    · exact hroom v hW o
    · exact h.margin ⟨t.1, (hout hv hW).1.1 t.2⟩ v hv o
  · by_cases huv : u ∈ W ∧ v ∈ W
    · have hc : curveChain S next u v = 0 :=
        curveChain_eq_zero_of_notMem h.curve (.inl (hWS u huv.1))
      rw [hc]
      by_cases hex : ∃ t : X', edgeSign Subtype.val (fun t => τ' t.1) t u v ≠ 0
      · obtain ⟨t, ht⟩ := hex
        obtain ⟨r, r', hl, hr, hr', hall⟩ := hpair u huv.1 v t ht
        have hne : r ≠ r' := fun e => hr (by rw [← e] at hr'; omega)
        rw [Finset.sum_filter, Finset.sum_eq_add r r' hne
          (fun e _ he => by
            rcases ne_or_eq (edgeSign Subtype.val (fun t => τ' t.1) e u v) 0 with h0 | h0
            · obtain ⟨hlt, -⟩ := hall e h0 he.1 he.2
              rw [if_neg]
              omega
            · simp [h0]) (by simp) (by simp), hr', hl]
        split_ifs <;> simp
      · push Not at hex
        exact Finset.sum_eq_zero fun t _ => hex t
    · rw [not_and_or] at huv
      obtain ⟨hto, hfrom⟩ := hedge huv
      rw [← h.boundary u v, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_bij_ne_zero
        (fun t _ ht => (hto t (fun h0 => ht (by simp [h0]))).choose)
        (fun t _ _ => Finset.mem_univ _)
        (fun t _ ht t' _ ht' e => Subtype.ext ?_) (fun r _ hr => ?_) fun t _ ht => ?_
      · rw [← (hto t fun h0 => ht (by simp [h0])).choose_spec.1,
          ← (hto t' fun h0 => ht' (by simp [h0])).choose_spec.1, e]
      · obtain ⟨t, et, es, el⟩ := hfrom r fun h0 => hr (by simp [h0])
        have ht : (if lev' t.1 = 0 then edgeSign Subtype.val (fun t => τ' t.1) t u v else 0) ≠ 0 :=
          by rwa [el, es]
        refine ⟨t, Finset.mem_univ t, ht, Subtype.ext ?_⟩
        rw [(hto t fun h0 => ht (by simp [h0])).choose_spec.1, et]
      · obtain ⟨-, es, el⟩ := (hto t fun h0 => ht (by simp [h0])).choose_spec
        rw [es, el]
  · by_cases hW : v ∈ W
    · exact hacute v hW
    · refine (h.acute v).congr fun o p => ?_
      simp only [IsExposed, mem_range_val]
      exact (hcorner v hW o p).1
  · have hW : u ∉ W ∨ v ∉ W := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact huv (curveChain_eq_zero_of_notMem h.curve (.inl (hWS u hc.1)))
    obtain ⟨hto, hfrom⟩ := hedge hW
    obtain ⟨t₀, t₁, l₀, l₁, e₀, e₁, hall⟩ := h.knot u v huv
    obtain ⟨s₀, f₀, g₀, m₀⟩ := hfrom t₀ (by rw [e₀]; exact huv)
    obtain ⟨s₁, f₁, g₁, m₁⟩ := hfrom t₁ (by rw [e₁]; exact huv)
    refine ⟨s₀, s₁, m₀.trans l₀, m₁.trans l₁, g₀.trans e₀, g₁.trans e₁, fun t ht => ?_⟩
    obtain ⟨r, fr, gr, -⟩ := hto t ht
    rcases hall r (by rw [gr]; exact ht) with rfl | rfl
    exacts [Or.inl (Subtype.ext (fr.symm.trans f₀.symm)),
      Or.inr (Subtype.ext (fr.symm.trans f₁.symm))]
  · by_cases hW : u ∈ W ∧ v ∈ W
    · exact hpair u hW.1 v t ht
    · rw [not_and_or] at hW
      obtain ⟨hto, hfrom⟩ := hedge hW
      obtain ⟨t₀, -, gt, -⟩ := hto t ht
      obtain ⟨r, r', hl, hr, hr', hothers⟩ := h.edges u v t₀ huv (by rw [gt]; exact ht)
      obtain ⟨s, fs, gs, ms⟩ := hfrom r hr
      obtain ⟨s', fs', gs', ms'⟩ := hfrom r' (by rw [hr']; exact neg_ne_zero.2 hr)
      refine ⟨s, s', (ms.trans hl).trans ms'.symm, by rw [gs]; exact hr,
        by rw [gs', hr', gs], fun e he h1 h2 => ?_⟩
      obtain ⟨e₀, fe, ge, le⟩ := hto e he
      obtain ⟨hlt, hall⟩ := hothers e₀ (by rw [ge]; exact he)
        (fun x => h1 (Subtype.ext (fe.symm.trans ((congrArg Subtype.val x).trans fs.symm))))
        (fun x => h2 (Subtype.ext (fe.symm.trans ((congrArg Subtype.val x).trans fs'.symm))))
      refine ⟨by rw [ms, ← le]; exact hlt, fun e' he' => ?_⟩
      obtain ⟨e₀', fe', ge', -⟩ := hto e' he'
      rcases hall e₀' (by rw [ge']; exact he') with x | x | x
      exacts [Or.inl (Subtype.ext (fe'.symm.trans ((congrArg Subtype.val x).trans fs.symm))),
        Or.inr (Or.inl (Subtype.ext (fe'.symm.trans ((congrArg Subtype.val x).trans fs'.symm)))),
        Or.inr (Or.inr (Subtype.ext (fe'.symm.trans ((congrArg Subtype.val x).trans fe))))]
  · by_cases hW : v ∈ W
    · exact hfree v hW t hv
    · obtain ⟨r, hr⟩ := h.free ⟨t.1, (hout hv hW).1.1 t.2⟩ v hv hS
      obtain ⟨o, p, he, -⟩ := hr.isFreeAt
      have hvr : v ∈ squareVertices r.1 := he ▸ squareVertices_octantFace v o p
      exact ⟨⟨r.1, (hout hvr hW).1.2 r.2⟩, hr.of_same (hcorner v hW) rfl⟩
  · have hW : v ∉ W := fun hW => hWS v hW hS
    rw [seesOneSign_iff_of_same (hcorner v hW) o]
    exact h.onCurve v hS o p (mem_range_val.2 ((hcorner v hW o p).1.1 (mem_range_val.1 he)))
  · -- reach
    let Meets : Square → Prop := fun s => ∃ v ∈ W, v ∈ squareVertices s
    let Reached : X' → Prop := fun t => ∃ r : X', ∃ u v, curveChain S next u v ≠ 0 ∧
      edgeSign Subtype.val (fun t => τ' t.1) r u v ≠ 0 ∧
      ReflTransGen (TonguePasses S next (Subtype.val : X' → Square) fun t => τ' t.1) r t
    let Good : Square → Prop := fun s =>
      (Meets s → ∀ y : X', Meets y.1 → (part' y.1 = part s ∨ part s = top) → Reached y) ∧
        (¬ Meets s → ∀ hs : s ∈ X', Reached ⟨s, hs⟩)
    -- what is reached off `W` spreads over its part
    have hspread : ∀ x : X', Reached x → x.1 ∈ X → ¬ squareVertices x.1 ⊆ W → Good x.1 :=
      fun x hx hxX hsub => ⟨fun hm y hy hP => by
          obtain ⟨r, u, v, hc, hr, hp⟩ := hx
          refine ⟨r, u, v, hc, hr, hp.trans (hlink x y hm hy ?_)⟩
          rw [hpart x.1 hxX hsub hm]
          exact hP.imp Eq.symm id,
        fun _ _ => hx⟩
    suffices hgood : ∀ x : X, Good x.1 by
      by_cases hm : Meets t.1
      · obtain ⟨s, hs, hms, hP⟩ := hold
        exact (hgood ⟨s, hs⟩).1 hms t hm (.inr hP)
      · have hX : t.1 ∈ X :=
          (hsame _ fun hsub => hm ⟨_, hsub (mem_squareVertices.2 (.inl rfl)),
            mem_squareVertices.2 (.inl rfl)⟩).1.1 t.2
        exact (hgood ⟨_, hX⟩).2 hm t.2
    intro x
    obtain ⟨r, u, v, hc, hr, hp⟩ := h.reach x
    induction hp with
    | refl =>
      have hu : u ∉ W := fun hu => hc (curveChain_eq_zero_of_notMem h.curve (.inl (hWS u hu)))
      obtain ⟨s, fs, gs, -⟩ := (hedge (.inl hu)).2 r hr
      exact fs ▸ hspread s ⟨s, u, v, hc, by rw [gs]; exact hr, .refl⟩ (fs ▸ r.2)
        fun hsub => hu (hsub (fs ▸ (mem_squareVertices_of_boundary (right_ne_zero_of_mul hr)).1))
    | @tail a b _ hab ih =>
      obtain ⟨u', v', hc', ha, hb, halone⟩ := hab
      have hb0 : edgeSign Subtype.val (fun t => τ t.1) b u' v' ≠ 0 := by
        rw [hb]; exact neg_ne_zero.2 ha
      have hma := mem_squareVertices_of_boundary (right_ne_zero_of_mul ha)
      have hmb := mem_squareVertices_of_boundary (right_ne_zero_of_mul hb0)
      by_cases hu' : u' ∈ W
      · -- a pass at `W`
        refine ⟨fun _ y hy hP => ih.1 ⟨u', hu', hma.1⟩ y hy ?_,
          fun hn => absurd ⟨u', hu', hmb.1⟩ hn⟩
        rcases hpass a b u' hu' v' ha hb halone with e | e
        exacts [by rwa [e], .inr e]
      obtain ⟨hto, hfrom⟩ := hedge (u := u') (v := v') (.inl hu')
      obtain ⟨a', fa, ga, -⟩ := hfrom a ha
      obtain ⟨b', fb, gb, -⟩ := hfrom b hb0
      have hpass' : TonguePasses S next (Subtype.val : X' → Square) (fun t => τ' t.1) a' b' :=
        ⟨u', v', hc', by rw [ga]; exact ha, by rw [gb, hb, ga], fun e he => by
          obtain ⟨e₀, fe, ge, -⟩ := hto e (by rw [he, ga]; exact ha)
          have := halone e₀ (by rw [ge, he, ga])
          exact Subtype.ext (fe.symm.trans ((congrArg Subtype.val this).trans fa.symm))⟩
      have ha' : Reached a' := by
        by_cases hm : Meets a.1
        · exact ih.1 hm a' (fa ▸ hm) (.inl (fa ▸ hpart a.1 a.2 (fun hsub => hu' (hsub hma.1)) hm))
        · exact (show (⟨a.1, fa ▸ a'.2⟩ : X') = a' from Subtype.ext fa.symm) ▸ ih.2 hm (fa ▸ a'.2)
      have hb' : Reached b' := by
        obtain ⟨r', u, v, hc, hr, hp⟩ := ha'
        exact ⟨r', u, v, hc, hr, hp.tail hpass'⟩
      exact fb ▸ hspread b' hb' (fb ▸ b.2) fun hsub => hu' (hsub (fb ▸ hmb.1))

end FloerLinks.Detection
