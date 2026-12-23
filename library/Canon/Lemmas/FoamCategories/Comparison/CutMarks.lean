/-
The marks of labels `n` cut.
-/
import Canon.Lemmas.FoamCategories.Comparison.CutTwist
import Canon.Lemmas.FoamCategories.Comparison.HeadElimination
import Canon.Lemmas.FoamCategories.Comparison.MappedStates

/-!
# Marks of labels `n` cut

Let links of `n` rows join alphabets and marks of label `n`, each mark being left by one link and
entered by one.  Beside one block of `n` zero rows for each mark, their tensor product has the
homology of the links with the marks set to `0`.

* `FoamCat.ColouredKR.Factor.markLink`, `FoamCat.ColouredKR.Factor.cutLink`: the links.
* `FoamCat.ColouredKR.sameTotal_cutMark`: one mark cut.
* `FoamCat.ColouredKR.sameTotal_cutMarks`: **all the cuts**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ τ : Type}

/-- A side of a link of `n` rows: an alphabet or a mark. -/
abbrev LinkSide (k σ : Type) [CommRing k] (n : ℕ) (N : Type) : Type :=
  (Fin n → MvPolynomial σ k) ⊕ N

variable [Field k] {n : ℕ} {N : Type}

/-- The weights of variables and of the alphabets of marks of label `n`. -/
abbrev markWeight (wt : σ → ℤ) : σ ⊕ N × Fin n → ℤ :=
  Sum.elim wt fun x => 2 * (((x.2 : ℕ) : ℤ) + 1)

/-- The inclusion of the ring without marks. -/
abbrev markIncl : MvPolynomial σ k →ₐ[k] MvPolynomial (σ ⊕ N × Fin n) k :=
  rename Sum.inl

/-- The alphabet of a side. -/
def sideAlphabet (p : LinkSide k σ n N) (i : Fin n) : MvPolynomial (σ ⊕ N × Fin n) k :=
  p.elim (fun x => markIncl (x i)) fun e => X (Sum.inr (e, i))

/-- The link between two sides, shifted. -/
def Factor.markLink (q : ℤ × LinkSide k σ n N × LinkSide k σ n N) :
    Factor k (σ ⊕ N × Fin n) :=
  Factor.link n q.1 (sideAlphabet q.2.1) (sideAlphabet q.2.2)

/-- The link between two sides with the marks at `0`. -/
def Factor.cutLink (q : ℤ × LinkSide k σ n N × LinkSide k σ n N) : Factor k σ :=
  Factor.link n q.1 (q.2.1.elim id 0) (q.2.2.elim id 0)

/-- The given alphabets of a side are homogeneous. -/
def LinkSide.IsHomogeneous (wt : σ → ℤ) (p : LinkSide k σ n N) : Prop :=
  ∀ x, p = Sum.inl x → ∀ i, IsWeightedHomogeneous wt (x i) (2 * (((i : ℕ) : ℤ) + 1))

variable {wt : σ → ℤ}

/-- The inclusion keeps degrees. -/
theorem isWeightedHomogeneous_markIncl {p : MvPolynomial σ k} {j : ℤ}
    (hp : IsWeightedHomogeneous wt p j) :
    IsWeightedHomogeneous (markWeight (N := N) (n := n) wt) (markIncl p) j := by
  rw [markIncl, show rename (Sum.inl : σ → σ ⊕ N × Fin n) =
    aeval (R := k) fun v => (X (Sum.inl v) : MvPolynomial (σ ⊕ N × Fin n) k) from
    algHom_ext fun v => by simp]
  exact isWeightedHomogeneous_aeval
    (fun v => isWeightedHomogeneous_X k (markWeight wt) (Sum.inl v)) hp

/-- The alphabet of a homogeneous side is homogeneous. -/
theorem isWeightedHomogeneous_sideAlphabet {p : LinkSide k σ n N} (hp : p.IsHomogeneous wt)
    (i : Fin n) : IsWeightedHomogeneous (markWeight wt) (sideAlphabet p i)
      (2 * (((i : ℕ) : ℤ) + 1)) := by
  rcases p with x | e
  · exact isWeightedHomogeneous_markIncl (hp x rfl i)
  · exact isWeightedHomogeneous_X k (markWeight wt) (Sum.inr (e, i))

/-- A link between homogeneous sides is morphic. -/
theorem exists_isMorphic_markLink {q : ℤ × LinkSide k σ n N × LinkSide k σ n N}
    (h₁ : q.2.1.IsHomogeneous wt) (h₂ : q.2.2.IsHomogeneous wt) :
    ∃ w, (Factor.markLink q).IsMorphic (markWeight wt) ((n : ℤ) + 1) w :=
  ⟨_, Factor.isMorphic_link (isWeightedHomogeneous_sideAlphabet h₁)
    (isWeightedHomogeneous_sideAlphabet h₂)⟩

variable [DecidableEq N] (E : N)

/-- A side with the mark `E` at `0`. -/
def killSide : LinkSide k σ n N → LinkSide k σ n {e : N // e ≠ E} :=
  Sum.elim Sum.inl fun e => if h : e = E then Sum.inl 0 else Sum.inr ⟨e, h⟩

/-- A link with the mark `E` at `0`. -/
def killLinkEnds (q : ℤ × LinkSide k σ n N × LinkSide k σ n N) :
    ℤ × LinkSide k σ n {e : N // e ≠ E} × LinkSide k σ n {e : N // e ≠ E} :=
  (q.1, killSide E q.2.1, killSide E q.2.2)

/-- A side with `E` at `0` is homogeneous if the side is. -/
theorem isHomogeneous_killSide {p : LinkSide k σ n N} (hp : p.IsHomogeneous wt) :
    (killSide E p).IsHomogeneous wt := by
  intro x hx i
  rcases p with y | e
  · simp only [killSide, Sum.elim_inl, Sum.inl.injEq] at hx
    subst hx
    exact hp y rfl i
  · simp only [killSide, Sum.elim_inr] at hx
    split_ifs at hx
    obtain rfl := Sum.inl.inj hx
    exact isWeightedHomogeneous_zero k wt _

/-- The inclusion of the ring without the mark `E`. -/
def exceptIncl : MvPolynomial (σ ⊕ {e : N // e ≠ E} × Fin n) k →ₐ[k]
    MvPolynomial (σ ⊕ N × Fin n) k :=
  rename (Sum.map id fun x => (x.1.1, x.2))

/-- Other sides are those without the mark. -/
theorem exceptIncl_sideAlphabet {p : LinkSide k σ n N} (hp : p ≠ Sum.inr E) (i : Fin n) :
    exceptIncl E (sideAlphabet (killSide E p) i) = sideAlphabet p i := by
  rcases p with x | e
  · change rename _ (rename Sum.inl (x i)) = rename Sum.inl (x i)
    rw [rename_rename]
    rfl
  · have he : e ≠ E := fun h => hp (h ▸ rfl)
    simp [sideAlphabet, killSide, he, exceptIncl]

variable (v : Fin n → MvPolynomial (σ ⊕ {e : N // e ≠ E} × Fin n) k)

/-- The substitution of `v` for the alphabet of the mark `E`. -/
def substMark : MvPolynomial (σ ⊕ N × Fin n) k →ₐ[k]
    MvPolynomial (σ ⊕ {e : N // e ≠ E} × Fin n) k :=
  aeval (Sum.elim (fun u => X (Sum.inl u))
    fun x => if h : x.1 = E then v x.2 else X (Sum.inr (⟨x.1, h⟩, x.2)))

/-- The substitution is a retraction. -/
theorem substMark_exceptIncl (p : MvPolynomial (σ ⊕ {e : N // e ≠ E} × Fin n) k) :
    substMark E v (exceptIncl E p) = p :=
  AlgHom.congr_fun (show (substMark E v).comp (exceptIncl E) = AlgHom.id k _ from
    algHom_ext fun z => by
      rcases z with u | ⟨e, i⟩
      · simp [substMark, exceptIncl]
      · simp [substMark, exceptIncl, e.2]) p

/-- The substitution fixes the ring without marks. -/
theorem substMark_markIncl (p : MvPolynomial σ k) : substMark E v (markIncl p) = markIncl p :=
  AlgHom.congr_fun (show (substMark E v).comp markIncl = markIncl from
    algHom_ext fun u => by simp [substMark]) p

/-- The substitution on the alphabet of a side. -/
theorem substMark_sideAlphabet {p : LinkSide k σ n N} (hp : p ≠ Sum.inr E) :
    substMark E v ∘ sideAlphabet p = sideAlphabet (killSide E p) := funext fun i => by
  rw [Function.comp_apply, ← exceptIncl_sideAlphabet E hp i, substMark_exceptIncl]

/-- **Differences from `v` eliminate the alphabet of the mark.** -/
theorem substMark_elimination :
    RingHom.ker (substMark E v).toRingHom =
        Ideal.span (Set.range fun i => X (Sum.inr (E, i)) - exceptIncl E (v i)) ∧
      Koszul.IsExact (fun i => X (Sum.inr (E, i)) - exceptIncl E (v i)) := by
  refine ⟨?_, ?_⟩
  · rw [ker_eq_span_of_section _ _ (substMark_exceptIncl E v)]
    refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨z, rfl⟩
    · rcases z with u | ⟨e, i⟩
      · simp [substMark, exceptIncl]
      · by_cases h : e = E
        · subst h
          exact Ideal.subset_span ⟨i, by simp [substMark]⟩
        · simp [substMark, exceptIncl, h]
    · exact Ideal.subset_span ⟨Sum.inr (E, z), by simp [substMark]⟩
  · refine fun x h₀ hx => Koszul.exists_lowering_eq _ (fun i => (i : ℕ)) Fin.val_injective
      (fun r p hp => ?_) x h₀ hx
    have h := mem_span_of_linear (z := fun i : Fin n => (Sum.inr (E, i) : σ ⊕ N × Fin n))
      (fun i l h => by simpa using h) (g := fun i => exceptIncl E (v i)) (fun i => ?_)
      (G := ∅) (Set.empty_subset _) r p
    · simp only [Set.empty_union] at h
      exact h hp
    · rw [supported_eq_range_rename, AlgHom.mem_range]
      have hz : ∀ z : σ ⊕ {e : N // e ≠ E} × Fin n, Sum.map id (fun x => (x.1.1, x.2)) z ∈
          (Set.range fun i : Fin n => (Sum.inr (E, i) : σ ⊕ N × Fin n))ᶜ := by
        rintro (u | ⟨e, l'⟩) ⟨l, hl⟩
        · simp at hl
        · exact e.2 (Prod.ext_iff.1 (Sum.inr.inj hl)).1.symm
      refine ⟨rename (fun z => ⟨_, hz z⟩) (v i), ?_⟩
      rw [rename_rename]
      rfl

/-- Shifts moved among three first factors. -/
theorem sameTotal_shift₃ {γ : ℤ} {wt' : τ → ℤ} {c₁ c₂ c₃ : ℕ} {d₁ a₁ b₁ : _} {d₂ a₂ b₂ : _}
    {d₃ a₃ b₃ : _} {s₁ s₂ s₃ t₁ t₂ t₃ : ℤ} (hs : t₁ + t₂ + t₃ = s₁ + s₂ + s₃)
    (L : List (Factor k τ)) :
    SameTotal wt' wt' γ
      (listFamily (Factor.ofRows (c := c₁) γ s₁ d₁ a₁ b₁ :: Factor.ofRows (c := c₂) γ s₂ d₂ a₂ b₂ ::
        Factor.ofRows (c := c₃) γ s₃ d₃ a₃ b₃ :: L))
      (listFamily (Factor.ofRows γ t₁ d₁ a₁ b₁ :: Factor.ofRows γ t₂ d₂ a₂ b₂ ::
        Factor.ofRows γ t₃ d₃ a₃ b₃ :: L)) := by
  let F := listFamily (Factor.ofRows (c := c₁) γ s₁ d₁ a₁ b₁ ::
    Factor.ofRows (c := c₂) γ s₂ d₂ a₂ b₂ :: Factor.ofRows (c := c₃) γ s₃ d₃ a₃ b₃ :: L)
  let F' := listFamily (Factor.ofRows γ t₁ d₁ a₁ b₁ :: Factor.ofRows γ t₂ d₂ a₂ b₂ ::
    Factor.ofRows γ t₃ d₃ a₃ b₃ :: L)
  let e : ∀ i, (F i).Gen ≃ (F' i).Gen := fun
    | ⟨0, _⟩ => Equiv.refl _
    | ⟨1, _⟩ => Equiv.refl _
    | ⟨2, _⟩ => Equiv.refl _
    | ⟨_ + 3, _⟩ => Equiv.refl _
  let p : Fin (L.length + 3) → ℤ := fun
    | ⟨0, _⟩ => t₁ - s₁
    | ⟨1, _⟩ => t₂ - s₂
    | ⟨2, _⟩ => t₃ - s₃
    | ⟨_ + 3, _⟩ => 0
  refine (sameTotal_equiv (F := F) (F' := F') e p ?_ ?_ ?_ ?_ ?_ ?_).1
  · show ∑ i : Fin (L.length + 3), p i = 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin L.length)))
        (f := fun i => p i.succ.succ.succ) (fun i _ => rfl)]
    change t₁ - s₁ + (t₂ - s₂ + (t₃ - s₃ + 0)) = 0
    omega
  all_goals rintro ⟨_ | _ | _ | j, hj⟩ g
  all_goals first
    | rfl
    | exact Finsupp.mapDomain_id.symm
    | exact (add_zero _).symm
    | (change rowsDegree γ t₁ d₁ g = rowsDegree γ s₁ d₁ g + (t₁ - s₁)
       simp only [rowsDegree]
       ring)
    | (change rowsDegree γ t₂ d₂ g = rowsDegree γ s₂ d₂ g + (t₂ - s₂)
       simp only [rowsDegree]
       ring)
    | (change rowsDegree γ t₃ d₃ g = rowsDegree γ s₃ d₃ g + (t₃ - s₃)
       simp only [rowsDegree]
       ring)

variable [CharZero k]

/-- **One mark cut.**  Beside a block of zero rows, the two links at a mark are those with the
mark at `0`. -/
theorem sameTotal_cutMark {sv su : ℤ} {pu pv : LinkSide k σ n N} (hpu : pu ≠ Sum.inr E)
    (hpv : pv ≠ Sum.inr E) (hu : pu.IsHomogeneous wt) (hv : pv.IsHomogeneous wt)
    (R : List (ℤ × LinkSide k σ n N × LinkSide k σ n N))
    (hR : ∀ q ∈ R, q.2.1 ≠ Sum.inr E ∧ q.2.2 ≠ Sum.inr E) (L : List (Factor k σ)) :
    SameTotal (markWeight wt) (markWeight wt) ((n : ℤ) + 1)
      (listFamily (Factor.markLink (sv, Sum.inr E, pv) ::
        Factor.markLink (0, Sum.inl 0, Sum.inl 0) :: Factor.markLink (su, pu, Sum.inr E) ::
        (R.map Factor.markLink ++ L.map (Factor.map · markIncl.toRingHom))))
      (listFamily (Factor.markLink (killLinkEnds E (su, pu, Sum.inr E)) ::
        Factor.markLink (killLinkEnds E (sv, Sum.inr E, pv)) ::
        ((R.map (killLinkEnds E)).map Factor.markLink ++
          L.map (Factor.map · markIncl.toRingHom)))) := by
  let LN : List (Factor k (σ ⊕ N × Fin n)) :=
    R.map Factor.markLink ++ L.map (Factor.map · markIncl.toRingHom)
  let LN' : List (Factor k (σ ⊕ {e : N // e ≠ E} × Fin n)) :=
    (R.map (killLinkEnds E)).map Factor.markLink ++ L.map (Factor.map · markIncl.toRingHom)
  let v := sideAlphabet (killSide E pv)
  let Fs := Factor.link n 0 (sideAlphabet (Sum.inr E : LinkSide k σ n N)) (sideAlphabet pv) ::
    Factor.link n su (sideAlphabet (Sum.inl 0 : LinkSide k σ n N))
      (sideAlphabet (Sum.inl 0 : LinkSide k σ n N)) ::
    Factor.link n sv (sideAlphabet pu) (sideAlphabet (Sum.inr E)) :: LN
  refine (sameTotal_shift₃ (by ring : (0 : ℤ) + su + sv = sv + 0 + su) LN).trans ?_
  change SameTotal _ _ _ (listFamily Fs) _
  obtain ⟨e, he, hq₀⟩ := isKoszulHead_ofRows (γ := (n : ℤ) + 1) (F := listFamily Fs)
    (m := LN.length + 2) rfl
  have hb : (fun i => sideAlphabet (Sum.inr E : LinkSide k σ n N) i - sideAlphabet pv i) =
      fun i => X (Sum.inr (E, i)) - exceptIncl E (v i) := funext fun i => by
    rw [exceptIncl_sideAlphabet E hpv]
    rfl
  obtain ⟨hker, hexact⟩ := substMark_elimination E v
  have hvh := isWeightedHomogeneous_sideAlphabet (isHomogeneous_killSide E hv)
  have hdeg : ∀ p j, IsWeightedHomogeneous (markWeight wt) p j →
      IsWeightedHomogeneous (markWeight wt) (substMark E v p) j := fun p j hp => by
    refine isWeightedHomogeneous_aeval (fun z => ?_) hp
    rcases z with u | ⟨e, i⟩
    · exact isWeightedHomogeneous_X k (markWeight wt) (Sum.inl u)
    · simp only [Sum.elim_inr]
      split_ifs with h
      · exact hvh i
      · exact isWeightedHomogeneous_X k (markWeight wt)
          (Sum.inr ((⟨e, h⟩ : {e : N // e ≠ E}), i) : σ ⊕ {e : N // e ≠ E} × Fin n)
  refine (sameTotal_eliminate (ψ := substMark E v) he (hb ▸ hexact)
    ((hq₀ ∅).trans (by simp [rowsDegree])) (fun p => ⟨_, substMark_exceptIncl E v p⟩)
    (hb ▸ hker) hdeg).trans ?_
  let Z' : Factor k (σ ⊕ {e : N // e ≠ E} × Fin n) :=
    Factor.link n su (0 : Fin n → MvPolynomial (σ ⊕ {e : N // e ≠ E} × Fin n) k) 0
  refine SameTotal.trans (sameTotal_of_eq (L' := Z' ::
    Factor.link n sv (sideAlphabet (killSide E pu)) v :: LN') ?_) ?_
  · have hzero : substMark E v ∘ sideAlphabet (Sum.inl 0 : LinkSide k σ n N) = 0 :=
      funext fun i => by simp [sideAlphabet]
    have hE : substMark E v ∘ sideAlphabet (Sum.inr E : LinkSide k σ n N) = v :=
      funext fun i => by simp [sideAlphabet, substMark]
    simp only [List.map_cons, Factor.map_link, hzero, hE, substMark_sideAlphabet E v hpu, LN, LN',
      List.map_append, List.map_map, Z']
    refine congrArg (List.cons _) (congrArg (List.cons _) (congrArg₂ (· ++ ·)
      (List.map_congr_left fun q hq => ?_) (List.map_congr_left fun G _ => ?_)))
    · simp only [Function.comp_apply, Factor.markLink, killLinkEnds, Factor.map_link,
        substMark_sideAlphabet E v (hR q hq).1, substMark_sideAlphabet E v (hR q hq).2]
    · exact (Factor.map_map G _ _).trans
        (congrArg (Factor.map G) (RingHom.ext fun p => substMark_markIncl E v p))
  refine (sameTotal_cut (wt := markWeight wt)
    (isWeightedHomogeneous_sideAlphabet (isHomogeneous_killSide E hu)) hvh su sv LN').1.trans
    (sameTotal_of_eq ?_)
  have h0 : sideAlphabet (Sum.inl 0 : LinkSide k σ n {e : N // e ≠ E}) = 0 :=
    funext fun i => by simp [sideAlphabet]
  have hkE : killSide E (Sum.inr E : LinkSide k σ n N) = Sum.inl 0 := by simp [killSide]
  simp only [Factor.markLink, killLinkEnds, hkE, h0, LN']

omit [CharZero k] in
/-- The marks that end links, without the mark `E`. -/
theorem filterMap_killSide (Q : List (ℤ × LinkSide k σ n N × LinkSide k σ n N))
    (f : ℤ × LinkSide k σ n N × LinkSide k σ n N → LinkSide k σ n N)
    (h : (Q.filterMap fun q => (f q).getRight?).Nodup ∧
      ∀ e, e ∈ Q.filterMap fun q => (f q).getRight?) :
    (Q.filterMap fun q => (killSide E (f q)).getRight?).Nodup ∧
      ∀ e, e ∈ Q.filterMap fun q => (killSide E (f q)).getRight? := by
  have e : (Q.filterMap fun q => (killSide E (f q)).getRight?).map Subtype.val =
      (Q.filterMap fun q => (f q).getRight?).filter (· ≠ E) := by
    rw [List.map_filterMap, List.filter_filterMap]
    refine List.filterMap_congr fun q _ => ?_
    rcases f q with x | e'
    · rfl
    · by_cases h : e' = E
      · simp [killSide, h, Option.filter]
      · simp [killSide, h, Option.filter]
  refine ⟨List.Nodup.of_map Subtype.val (e ▸ h.1.filter _), fun x => ?_⟩
  rw [← List.mem_map_of_injective Subtype.val_injective, e, List.mem_filter]
  exact ⟨h.2 x.1, by simpa using x.2⟩

omit [DecidableEq N] in
/-- **All the cuts.**  Links between alphabets and marks, each mark left once and entered once,
beside a block of zero rows for each mark, have the homology of the links with the marks at `0`. -/
theorem sameTotal_cutMarks [Fintype N] (Q : List (ℤ × LinkSide k σ n N × LinkSide k σ n N))
    (hQ : ∀ q ∈ Q, q.2.1.IsHomogeneous wt ∧ q.2.2.IsHomogeneous wt)
    (hout : (Q.filterMap fun q => q.2.1.getRight?).Nodup ∧
      ∀ e, e ∈ Q.filterMap fun q => q.2.1.getRight?)
    (hin : (Q.filterMap fun q => q.2.2.getRight?).Nodup ∧
      ∀ e, e ∈ Q.filterMap fun q => q.2.2.getRight?)
    (hloop : ∀ q ∈ Q, ∀ e, q.2.1 = Sum.inr e → q.2.2 ≠ Sum.inr e)
    (L : List (Factor k σ)) (hL : ∀ G ∈ L, ∃ w, G.IsMorphic wt ((n : ℤ) + 1) w) :
    SameTotal (markWeight wt) wt ((n : ℤ) + 1)
      (listFamily ((List.replicate (Fintype.card N) (0, Sum.inl 0, Sum.inl 0) ++ Q).map
          Factor.markLink ++ L.map (Factor.map · markIncl.toRingHom)))
      (listFamily (Q.map Factor.cutLink ++ L)) := by
  classical
  induction hc : Fintype.card N generalizing N with
  | zero =>
    have : IsEmpty N := Fintype.card_eq_zero_iff.1 hc
    let ψ : MvPolynomial (σ ⊕ N × Fin n) k →ₐ[k] MvPolynomial σ k :=
      aeval (Sum.elim X fun x => isEmptyElim x.1)
    have hψι : ∀ p, ψ (markIncl p) = p := fun p => AlgHom.congr_fun
      (show ψ.comp markIncl = AlgHom.id k _ from algHom_ext fun u => by simp [ψ]) p
    have hιψ : ∀ p, markIncl (ψ p) = p := fun p => AlgHom.congr_fun
      (show markIncl.comp ψ = AlgHom.id k _ from algHom_ext fun v => by
        rcases v with v | v
        · simp [ψ]
        · exact isEmptyElim v.1) p
    refine SameTotal.trans (sameTotal_map _ ψ
      ⟨Function.LeftInverse.injective hιψ, fun p => ⟨_, hψι p⟩⟩ fun p j hp =>
      isWeightedHomogeneous_aeval (fun v => ?_) hp) (sameTotal_of_eq ?_)
    · rcases v with v | v
      · exact isWeightedHomogeneous_X k wt v
      · exact isEmptyElim v.1
    simp only [List.replicate_zero, List.nil_append, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun q _ => ?_) ?_
    · obtain ⟨s, p₁, p₂⟩ := q
      have hp : ∀ p : LinkSide k σ n N, ψ ∘ sideAlphabet p = p.elim id 0 := by
        rintro (x | e)
        · exact funext fun i => hψι _
        · exact isEmptyElim e
      simp only [Function.comp_apply, Factor.markLink, Factor.map_link, hp, Factor.cutLink]
    · refine (List.map_congr_left fun G _ => ?_).trans (List.map_id L)
      refine (Factor.map_map G _ _).trans ?_
      rw [show ψ.toRingHom.comp markIncl.toRingHom = RingHom.id _ from RingHom.ext hψι]
      exact Sigma.ext rfl (heq_of_eq (funext fun g => Prod.ext rfl
        (Prod.ext (Finsupp.mapRange_id _) (Finsupp.mapRange_id _))))
  | succ m ih =>
    obtain ⟨E⟩ : Nonempty N := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨⟨sv, pe, pv⟩, hqv, hqvE⟩ := List.mem_filterMap.1 (hout.2 E)
    obtain ⟨⟨su, pu, pe'⟩, hqu, hquE⟩ := List.mem_filterMap.1 (hin.2 E)
    rw [Sum.getRight?_eq_some_iff] at hqvE hquE
    simp only at hqvE hquE
    subst hqvE hquE
    have hpv : pv ≠ Sum.inr E := hloop _ hqv E rfl
    have hpu : pu ≠ Sum.inr E := fun e => hloop _ hqu E e rfl
    have hne : ((su, pu, Sum.inr E) : ℤ × LinkSide k σ n N × LinkSide k σ n N) ≠
        (sv, Sum.inr E, pv) := fun e => hpu (congrArg (fun q => q.2.1) e)
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hqv
    have hqu' : (su, pu, Sum.inr E) ∈ A ++ B := by
      rw [hAB, List.mem_append, List.mem_cons] at hqu
      exact List.mem_append.2 (hqu.imp id fun h => h.resolve_left hne)
    obtain ⟨A', B', hAB'⟩ := List.append_of_mem hqu'
    set rest := A' ++ B' with hrest
    have hperm : Q.Perm ((sv, Sum.inr E, pv) :: (su, pu, Sum.inr E) :: rest) := by
      rw [hAB]
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      rw [hAB']
      exact List.perm_middle
    have hrestQ : ∀ q ∈ rest, q ∈ Q := fun q hq =>
      hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
    have hfree : ∀ q ∈ rest, q.2.1 ≠ Sum.inr E ∧ q.2.2 ≠ Sum.inr E := by
      have h₁ := (hperm.filterMap fun q => q.2.1.getRight?).nodup_iff.1 hout.1
      have h₂ := (hperm.filterMap fun q => q.2.2.getRight?).nodup_iff.1 hin.1
      refine fun q hq => ⟨fun e => ?_, fun e => ?_⟩
      · have hm : E ∈ rest.filterMap fun q => q.2.1.getRight? :=
          List.mem_filterMap.2 ⟨q, hq, by rw [e]; rfl⟩
        rcases pu with x | e' <;>
          simp only [List.filterMap_cons, Sum.getRight?_inr, Sum.getRight?_inl] at h₁ <;>
          simp [hm] at h₁
      · have hm : E ∈ rest.filterMap fun q => q.2.2.getRight? :=
          List.mem_filterMap.2 ⟨q, hq, by rw [e]; rfl⟩
        rcases pv with x | e' <;>
          simp only [List.filterMap_cons, Sum.getRight?_inr, Sum.getRight?_inl] at h₂ <;>
          simp [hm] at h₂
    have hQ' : ∀ q ∈ Q.map (killLinkEnds E), q.2.1.IsHomogeneous wt ∧ q.2.2.IsHomogeneous wt := by
      intro q' hq'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      exact ⟨isHomogeneous_killSide E (hQ q hq).1, isHomogeneous_killSide E (hQ q hq).2⟩
    have hout' : ((Q.map (killLinkEnds E)).filterMap fun q => q.2.1.getRight?).Nodup ∧
        ∀ e, e ∈ (Q.map (killLinkEnds E)).filterMap fun q => q.2.1.getRight? := by
      rw [List.filterMap_map]
      exact filterMap_killSide E Q (fun q => q.2.1) hout
    have hin' : ((Q.map (killLinkEnds E)).filterMap fun q => q.2.2.getRight?).Nodup ∧
        ∀ e, e ∈ (Q.map (killLinkEnds E)).filterMap fun q => q.2.2.getRight? := by
      rw [List.filterMap_map]
      exact filterMap_killSide E Q (fun q => q.2.2) hin
    have hloop' : ∀ q ∈ Q.map (killLinkEnds E), ∀ e, q.2.1 = Sum.inr e → q.2.2 ≠ Sum.inr e := by
      intro q' hq' e h₁ h₂
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq' 
      have key : ∀ p : LinkSide k σ n N, killSide E p = Sum.inr e → p = Sum.inr e.1 := by
        rintro (x | e') h
        · simp [killSide] at h
        · simp only [killSide, Sum.elim_inr] at h
          split_ifs at h
          rw [← Sum.inr.inj h]
      exact hloop q hq e.1 (key _ h₁) (key _ h₂)
    have hcard : Fintype.card {e : N // e ≠ E} = m := by
      rw [Fintype.card_subtype_compl]
      simp only [Fintype.card_subtype_eq]
      omega
    let z : ℤ × LinkSide k σ n N × LinkSide k σ n N := (0, Sum.inl 0, Sum.inl 0)
    have hhom0 : ∀ (M : Type), LinkSide.IsHomogeneous wt (Sum.inl 0 : LinkSide k σ n M) :=
      fun M x hx i => Sum.inl.inj hx ▸ isWeightedHomogeneous_zero k wt _
    have hincl : ∀ (M : Type) (G : Factor k (σ ⊕ M × Fin n)),
        G ∈ L.map (Factor.map · (markIncl (N := M)).toRingHom) →
        ∃ w, G.IsMorphic (markWeight wt) ((n : ℤ) + 1) w := by
      intro M G hG
      obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.1 hG
      obtain ⟨w, hw⟩ := hL G₀ hG₀
      exact ⟨_, hw.map fun p j hp => isWeightedHomogeneous_markIncl hp⟩
    refine SameTotal.trans ((sameTotal_perm
      (L' := Factor.markLink (sv, Sum.inr E, pv) :: Factor.markLink z ::
        Factor.markLink (su, pu, Sum.inr E) ::
        ((List.replicate m z ++ rest).map Factor.markLink ++
          L.map (Factor.map · markIncl.toRingHom))) ?_ ?_).trans
      ((sameTotal_cutMark E hpu hpv (hQ _ hqu).1 (hQ _ hqv).2 (List.replicate m z ++ rest)
        (fun q hq => ?_) L).trans ?_)) ((ih (Q.map (killLinkEnds E)) hQ' hout' hin' hloop'
          hcard).trans (sameTotal_of_eq ?_))
    · rw [← List.cons_append, ← List.cons_append, ← List.cons_append]
      refine List.Perm.append_right _ ?_
      rw [List.replicate_succ, List.cons_append, List.map_cons]
      refine ((((List.Perm.refl _).append hperm).map _).cons _).trans ?_
      simp only [List.map_append, List.map_cons]
      refine (((List.perm_middle).trans (List.perm_middle.cons _)).cons _).trans ?_
      exact List.Perm.swap ..
    · intro G hG
      rcases List.mem_append.1 hG with hG | hG
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hG
        rcases List.mem_append.1 hq with hq | hq
        · rw [(List.mem_replicate.1 hq).2]
          exact exists_isMorphic_markLink (hhom0 N) (hhom0 N)
        · exact exists_isMorphic_markLink (hQ q hq).1 (hQ q hq).2
      · exact hincl N G hG
    · rcases List.mem_append.1 hq with hq | hq
      · rw [(List.mem_replicate.1 hq).2]
        exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
      · exact hfree q hq
    · refine sameTotal_perm ?_ fun G hG => ?_
      · rw [← List.cons_append, ← List.cons_append]
        refine List.Perm.append_right _ ?_
        have e0 : killLinkEnds E z = (0, Sum.inl 0, Sum.inl 0) := rfl
        simp only [List.map_append, List.map_replicate, e0]
        refine List.Perm.trans ?_ ((List.Perm.refl _).append
          ((hperm.map (killLinkEnds E)).map Factor.markLink).symm)
        simp only [List.map_cons]
        exact ((List.perm_middle.trans (List.perm_middle.cons _)).trans (List.Perm.swap ..)).symm
      · simp only [← List.cons_append, List.mem_append] at hG
        rcases hG with hG | hG
        · simp only [List.mem_cons, List.mem_map] at hG
          rcases hG with rfl | rfl | ⟨q, ⟨q', hq', rfl⟩, rfl⟩
          · exact exists_isMorphic_markLink (isHomogeneous_killSide E (hQ _ hqu).1)
              (isHomogeneous_killSide E (hQ _ hqu).2)
          · exact exists_isMorphic_markLink (isHomogeneous_killSide E (hQ _ hqv).1)
              (isHomogeneous_killSide E (hQ _ hqv).2)
          · rcases List.mem_append.1 hq' with hq' | hq'
            · rw [(List.mem_replicate.1 hq').2]
              exact exists_isMorphic_markLink (hhom0 _) (hhom0 _)
            · exact exists_isMorphic_markLink (isHomogeneous_killSide E (hQ _ (hrestQ _ hq')).1)
                (isHomogeneous_killSide E (hQ _ (hrestQ _ hq')).2)
        · exact hincl _ G hG
    · refine congrArg (· ++ L) ?_
      rw [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      have key : ∀ p : LinkSide k σ n N, (killSide E p).elim id 0 = p.elim id 0 := by
        rintro (x | e)
        · rfl
        · simp only [killSide, Sum.elim_inr]
          split_ifs <;> rfl
      simp only [Function.comp_apply, Factor.cutLink, killLinkEnds, key]

end FoamCat.ColouredKR
