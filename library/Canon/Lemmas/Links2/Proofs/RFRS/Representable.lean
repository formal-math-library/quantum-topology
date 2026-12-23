/-
Representable elements in the proofs on virtual fibring and the official ones.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Chain
import Canon.Lemmas.Links2.Proofs.CharacterValuation.Novikov
import Canon.Lemmas.Links2.Proofs.RFRS.Rich
import Canon.Published2.RFRS.Representable

/-!
# Representable elements in two versions

Both versions follow a descending chain of groups and ask that an element of a division ring be a
sum of translates of limits of elements of the group ring, at all real characters in a family of
open sets that begins with a rich one.  The proofs take the coefficients of the element from a
matrix and so ask for more at each character, but the family may be replaced by the one of the
characters all of whose conjugates belong to it.  As for rich sets, an element is representable for
a set `O` of characters in the proofs exactly when the official definition applies to it with some
other set, whose closure contains `O`, in place of the irrational characters.

## Main results

* `representableAt_iff`: elements which are representable at a given level.
* `representable_iff`: elements which are representable at some level.
* `representable_of_representable`: official representable elements are representable in the proofs.
-/

open MonoidAlgebra Set Topology
open Published2.RFRS VirtualFibring
open Published2.Links.CharacterValuation (charEquiv)

namespace Published2.Links.RFRS

variable {K Γ D : Type*} [DivisionRing K] [Group Γ] [DivisionRing D] {ι : Γ →* D}
  {f : MonoidAlgebra K Γ →+* D}

section Transversal

variable {N H : Subgroup Γ} (R : Transversal N H) {ψ : RealChars N} {x : D}

/-- The entries of a sum. -/
theorem entry_sum (hι : CosetIndependent ι) {α : Type*} (s : Finset α) {x : α → D}
    (hx : ∀ i ∈ s, x i ∈ divClosure ι H) {t u : Γ} (ht : t ∈ R.reps) (hu : u ∈ R.reps) :
    R.entry ι (∑ i ∈ s, x i) t u = ∑ i ∈ s, R.entry ι (x i) t u := by
  refine R.entry_eq_of_sum hι (sum_mem hx) ht (a := fun u => ∑ i ∈ s, R.entry ι (x i) t u)
    (fun u _ => sum_mem fun i _ => R.entry_mem (x i) t u) ?_ hu
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => R.sum_entry (hx i hi) ht

open Classical in
/-- The entries of a translate of an element of the smaller division ring. -/
theorem entry_map_mul (hι : CosetIndependent ι) {g : Γ} (hg : g ∈ H) {y : D}
    (hy : y ∈ divClosure ι N) {t u : Γ} (ht : t ∈ R.reps) (hu : u ∈ R.reps) :
    R.entry ι (ι g * y) t u =
      if t * g * u⁻¹ ∈ N then ι (t * g) * y * ι (t * g)⁻¹ * ι (t * g * u⁻¹) else 0 := by
  have htg := H.mul_mem (R.subset t ht) hg
  refine R.entry_eq_of_sum hι (mul_mem (map_mem_divClosure hg) (divClosure_mono R.le hy)) ht
    (a := fun u => if t * g * u⁻¹ ∈ N then ι (t * g) * y * ι (t * g)⁻¹ * ι (t * g * u⁻¹) else 0)
    (fun u _ => ?_) ?_ hu
  · split_ifs with h
    · exact mul_mem (conj_mem_divClosure (R.normalised _ htg) hy) (map_mem_divClosure h)
    · exact zero_mem _
  · obtain ⟨d, hd, hdN⟩ := R.exists_rep _ htg
    rw [Finset.sum_eq_single d (fun v hv hvd => ?_) (fun h => absurd hd h), if_pos hdN]
    · rw [mul_assoc _ (ι _) (ι d), ← map_mul, inv_mul_cancel_right, mul_assoc _ (ι _) (ι _),
        ← map_mul, inv_mul_cancel, map_one, mul_one, map_mul, mul_assoc]
    · rw [if_neg fun h => hvd (R.eq_of_mem v hv d hd ?_), zero_mul]
      have := N.mul_mem (N.inv_mem h) hdN
      simpa [mul_assoc] using this

/-- An element which is approximable in the proofs is a sum of translates of limits. -/
theorem exists_sum_eq_of_isApproximable (hι : CosetIndependent ι) (hx : R.IsApproximable ι ψ x) :
    ∃ y : Γ → D, (∀ t ∈ R.reps, y t ∈ divClosure ι N ∧ IsValApproximable ι ψ (y t)) ∧
      ∑ t ∈ R.reps, ι t⁻¹ * y t = x := by
  classical
  obtain ⟨y, hy, hyx⟩ := exists_sum_eq_of_finite (ι := ι) R.le R.normalised
    (R.reps.map (Equiv.inv Γ).toEmbedding) (fun h hh => by
      obtain ⟨t, ht, htN⟩ := R.exists_rep h⁻¹ (H.inv_mem hh)
      exact ⟨t⁻¹, Finset.mem_map_of_mem (Equiv.inv Γ).toEmbedding ht,
        by simpa using N.inv_mem htN⟩) hx.1
  replace hyx : ∑ t ∈ R.reps, ι t⁻¹ * y t⁻¹ = x := by rwa [Finset.sum_map] at hyx
  have hm (s : Γ) (hs : s ∈ R.reps) : s⁻¹ ∈ H := H.inv_mem (R.subset s hs)
  refine ⟨fun t => y t⁻¹, fun t ht => ⟨hy _, ?_⟩, hyx⟩
  have h := hx.2 t ht 1 R.one_mem_reps
  rw [← hyx, entry_sum R hι _ (fun s hs => mul_mem (map_mem_divClosure (hm s hs))
    (divClosure_mono R.le (hy _))) ht R.one_mem_reps, Finset.sum_eq_single t
      (fun s hs hst => ?_) fun h => absurd ht h, entry_map_mul R hι (hm t ht) (hy _) ht
      R.one_mem_reps] at h
  · simpa using h
  · rw [entry_map_mul R hι (hm s hs) (hy _) ht R.one_mem_reps, if_neg]
    rw [inv_one, mul_one]
    exact fun h => hst (R.eq_of_mem t ht s hs h).symm

/-- An element which is a sum of translates of limits, for each conjugate of the character, is
approximable in the proofs. -/
theorem isApproximable_of_forall_mem (hι : CosetIndependent ι)
    (h : ∀ u (hu : u ∈ H), x ∈ AddSubgroup.closure {a | ∃ g ∈ H, ∃ y,
      (y ∈ divClosure ι N ∧ IsValApproximable ι (RealChars.conj u (R.normalised u hu) ψ) y) ∧
        a = ι g * y}) :
    R.IsApproximable ι ψ x := by
  have hx : ∀ u ∈ R.reps, x ∈ divClosure ι H ∧
      ∀ t ∈ R.reps, IsValApproximable ι ψ (R.entry ι x t u) := fun u hu => by
    have hx := h u (R.subset u hu)
    clear h
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, y, ⟨hy, hyu⟩, rfl⟩ := hx
      refine ⟨mul_mem (map_mem_divClosure hg) (divClosure_mono R.le hy), fun t ht => ?_⟩
      rw [entry_map_mul R hι hg hy ht hu]
      have hn := R.normalised _ (H.mul_mem (R.subset t ht) hg)
      split_ifs with hN
      · refine (hyu.conj hι hn (fun k => ?_) hy).mul hι (conj_mem_divClosure hn hy)
          (map_mem_divClosure hN)
          (isValApproximable_of_mem_cosetSpan hι (map_mem_cosetSpan hN))
        refine (congrArg (fun φ => (RealChars.conj u (R.normalised u (R.subset u hu)) φ).1 k)
          (RealChars.conj_eq_self hN (R.normalised _ (R.le hN)) ψ).symm).trans ?_
        exact congrArg ψ.1 (Subtype.ext (by simp [mul_assoc]))
      · exact isValApproximable_of_mem_cosetSpan hι (zero_mem _)
    | zero =>
      refine ⟨zero_mem _, fun t ht => ?_⟩
      rw [R.entry_eq_of_sum hι (zero_mem _) ht (a := fun _ => (0 : D)) (fun _ _ => zero_mem _)
        (by simp) hu]
      exact isValApproximable_of_mem_cosetSpan hι (zero_mem _)
    | add v w _ _ hv hw =>
      refine ⟨add_mem hv.1 hw.1, fun t ht => ?_⟩
      rw [R.entry_add hι hv.1 hw.1 ht hu]
      exact (hv.2 t ht).add hι (R.entry_mem v t u) (R.entry_mem w t u) (hw.2 t ht)
    | neg v _ hv =>
      refine ⟨neg_mem hv.1, fun t ht => ?_⟩
      rw [R.entry_neg hι hv.1 ht hu]
      exact (hv.2 t ht).neg hι
  exact ⟨(hx 1 R.one_mem_reps).1, fun t ht u hu => (hx u hu).2 t ht⟩

end Transversal

/-- The Novikov completion of the group ring of a subgroup, in the group ring of the group. -/
theorem representableOver_iff (hK : (⊥ : Subfield K) = ⊤) (hι : CosetIndependent ι)
    (hf : (f : MonoidAlgebra K Γ →* D).comp (of K Γ) = ι) {N H : Subgroup Γ} (ψ : RealChars N)
    (x : D) : RepresentableOver f H (charEquiv N ψ) x ↔ x ∈ AddSubgroup.closure {a | ∃ g ∈ H, ∃ y,
      (y ∈ divClosure ι N ∧ IsValApproximable ι ψ y) ∧ a = ι g * y} := by
  have hN : ((f.comp (mapDomainRingHom K N.subtype) : MonoidAlgebra K N →+* D) :
      MonoidAlgebra K N →* D).comp (of K N) = ι.comp N.subtype := by
    refine MonoidHom.ext fun n => ?_
    rw [← hf]
    exact congrArg f (mapDomain_single ..)
  have hg (g : Γ) : f (single g 1) = ι g := DFunLike.congr_fun hf g
  unfold RepresentableOver
  simp only [CharacterValuation.isNovikov_iff hK hι hN, hg]

/-- Elements of one coset of a subgroup conjugate its characters in the same way. -/
theorem conj_eq_conj {N : Subgroup Γ} {g t : Γ} (h : g * t⁻¹ ∈ N) (hg : ∀ k ∈ N, g * k * g⁻¹ ∈ N)
    (ht : ∀ k ∈ N, t * k * t⁻¹ ∈ N) (ψ : RealChars N) :
    RealChars.conj g hg ψ = RealChars.conj t ht ψ := by
  have hn (k : Γ) (hk : k ∈ N) : g * t⁻¹ * k * (g * t⁻¹)⁻¹ ∈ N :=
    N.mul_mem (N.mul_mem h hk) (N.inv_mem h)
  refine Eq.trans ?_ (congrArg (RealChars.conj t ht) (RealChars.conj_eq_self h hn ψ))
  exact Subtype.ext (funext fun k => congrArg ψ.1 (Subtype.ext (by simp [mul_assoc])))

section Chain

attribute [local instance] characterTopology

variable {G : ℕ → Subgroup Γ}

/-- The official representable elements at a given level, with any set `O` of characters of the
first term in place of the irrational ones. -/
def RepresentableAtOver (f : MonoidAlgebra K Γ →+* D) (hF : ∀ i, G (i + 1) ≤ G i)
    (O : Set (G 0 →* Multiplicative ℝ)) (n : ℕ) (x : D) : Prop :=
  ∃ U : ∀ m, Set (G m →* Multiplicative ℝ), IsRichOver hF O n (U n) ∧
    ∀ m ≥ n, IsOpen (U m) ∧ ∀ φ ∈ U m,
      φ.comp (Subgroup.inclusion (hF m)) ∈ U (m + 1) ∧ RepresentableOver f (G 0) φ x

/-- The official representable elements are representable over the irrational characters. -/
theorem representableAt_iff_over {hF : ∀ i, G (i + 1) ≤ G i} {n : ℕ} {x : D} :
    RepresentableAt f hF n x ↔ RepresentableAtOver f hF {φ | IsIrrational φ} n x :=
  exists_congr fun _ => and_congr_left fun _ => isRich_iff

/-- A set of characters which is rich over some set is rich over an open set around it. -/
theorem exists_isOpen_isRichOver {hF : ∀ i, G (i + 1) ≤ G i} {O : Set (G 0 →* Multiplicative ℝ)} :
    ∀ {n} {U : Set (G n →* Multiplicative ℝ)}, IsRichOver hF O n U →
      ∃ O', IsOpen O' ∧ O ⊆ O' ∧ IsRichOver hF O' n U
  | 0, U, ⟨hU, h⟩ => ⟨U, hU, h, hU, Subset.rfl⟩
  | n + 1, _, ⟨hU, h⟩ =>
    have ⟨O', hO', hO, h'⟩ := exists_isOpen_isRichOver (n := n) h
    ⟨O', hO', hO, hU, h'⟩

/-- The characters all of whose conjugates by elements of the first term lie in a given set. -/
def conjCore (h : IsChain G) {m : ℕ} (V : Set (RealChars (G m))) : Set (RealChars (G m)) :=
  {ψ | ∀ g (hg : g ∈ G 0), RealChars.conj g (h.normalised m g hg) ψ ∈ V}

/-- It is enough to look at the conjugates by representatives. -/
theorem conjCore_eq (h : IsChain G) {m : ℕ} (V : Set (RealChars (G m))) :
    conjCore h V = V ∩ ⋂ t ∈ (Finset.univ : Finset (h.transversal m).reps),
      RealChars.conj t.1 (h.normalised m t.1 ((h.transversal m).subset t.1 t.2)) ⁻¹' V := by
  ext ψ
  refine ⟨fun hψ => ⟨?_, mem_iInter₂.2 fun t _ => hψ t.1 ((h.transversal m).subset t.1 t.2)⟩,
    fun hψ g hg => ?_⟩
  · have h1 := hψ 1 (G 0).one_mem
    rwa [RealChars.conj_eq_self (G m).one_mem] at h1
  · obtain ⟨t, ht, hgt⟩ := (h.transversal m).exists_rep g hg
    rw [conj_eq_conj hgt _ (h.normalised m t ((h.transversal m).subset t ht))]
    exact mem_iInter₂.1 hψ.2 ⟨t, ht⟩ (Finset.mem_univ _)

/-- The characters all of whose conjugates lie in an open set form an open set. -/
theorem isOpen_conjCore (h : IsChain G) {m : ℕ} {V : Set (RealChars (G m))} (hV : IsOpen V) :
    IsOpen (conjCore h V) := by
  rw [conjCore_eq]
  exact hV.inter (isOpen_biInter_finset fun t _ => hV.preimage (RealChars.continuous_conj _ _))

/-- The characters all of whose conjugates lie in a rich set form a rich set. -/
theorem rich_conjCore (h : IsChain G) {O : Set (RealChars (G 0))} (hO : IsOpen O) {m : ℕ}
    {V : Set (RealChars (G m))} (hV : Rich h.antitone O m V) :
    Rich h.antitone O m (conjCore h V) := by
  classical
  rw [conjCore_eq]
  induction (Finset.univ : Finset (h.transversal m).reps) using Finset.induction_on with
  | empty => simpa using hV
  | insert t S _ ih =>
    rw [Finset.set_biInter_insert, inter_left_comm]
    exact (hV.comap_conj h.normalised ((h.transversal m).subset t.1 t.2)).inter hO ih

/-- **Representable elements at a given level.**  Let `ι` be a coset independent homomorphism from a
group to a division ring, and let `f` extend it to the group ring over a prime field.  An element of
the division closure of the first term of the chain is representable at level `n` over `O` in the
proofs exactly when the official definition applies to it with some set of characters, whose closure
contains `O`, in place of the irrational ones. -/
theorem representableAt_iff (hK : (⊥ : Subfield K) = ⊤) (hι : CosetIndependent ι)
    (hf : (f : MonoidAlgebra K Γ →* D).comp (of K Γ) = ι) (h : IsChain G)
    (O : Set (RealChars (G 0))) (n : ℕ) (x : D) :
    h.RepresentableAt ι n O x ↔ x ∈ divClosure ι (G 0) ∧ ∃ O', O ⊆ closure O' ∧
      RepresentableAtOver f (fun i => h.antitone i.le_succ) (charHomeomorph (G 0) '' O') n x := by
  constructor
  · rintro ⟨hx, A, hA, hr, happ⟩
    obtain ⟨O', hO, hO'⟩ := (rich_iff h.antitone O n (A n)).1 hr
    refine ⟨hx, O', hO, fun m => charHomeomorph (G m) '' A m, hO', fun m hm =>
      ⟨(charHomeomorph (G m)).isOpenMap _ (hA.1 m), ?_⟩⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨⟨_, hA.2 m hm hψ, rfl⟩, (representableOver_iff hK hι hf ψ x).2 ?_⟩
    obtain ⟨y, hy, rfl⟩ := exists_sum_eq_of_isApproximable _ hι (happ m hm ψ hψ)
    exact sum_mem fun t ht => AddSubgroup.subset_closure
      ⟨t⁻¹, (G 0).inv_mem ((h.transversal m).subset t ht), y t, hy t ht, rfl⟩
  · rintro ⟨hx, O', hO, U, hU, hUm⟩
    have hV (m : ℕ) (hm : n ≤ m) : IsOpen (charHomeomorph (G m) ⁻¹' U m) :=
      (hUm m hm).1.preimage (charHomeomorph (G m)).continuous
    let A (m : ℕ) : Set (RealChars (G m)) :=
      {ψ | n ≤ m → ψ ∈ conjCore h (charHomeomorph (G m) ⁻¹' U m)}
    have hA (m : ℕ) (hm : n ≤ m) : A m = conjCore h (charHomeomorph (G m) ⁻¹' U m) :=
      Set.ext fun ψ => ⟨fun hψ => hψ hm, fun hψ _ => hψ⟩
    refine ⟨hx, A, ⟨fun m => ?_, fun m hm ψ hψ _ g hg => ((hUm m hm).2 _ (hψ hm g hg)).1⟩, ?_,
      fun m hm ψ hψ => isApproximable_of_forall_mem _ hι fun u hu =>
        (representableOver_iff hK hι hf _ x).1 ((hUm m hm).2 _ (hψ hm u hu)).2⟩
    · by_cases hm : n ≤ m
      · exact (hA m hm).symm ▸ isOpen_conjCore h (hV m hm)
      · exact (eq_univ_of_forall fun ψ h => absurd h hm : A m = univ) ▸ isOpen_univ
    · obtain ⟨O₁, hO₁, hOO₁, hU₁⟩ := exists_isOpen_isRichOver hU
      have hr := rich_conjCore h (hO₁.preimage (charHomeomorph (G 0)).continuous)
        (rich_of_isRichOver h.antitone (U := charHomeomorph (G n) ⁻¹' U n) (by
          rwa [image_preimage_eq _ (charHomeomorph (G 0)).surjective,
            image_preimage_eq _ (charHomeomorph (G n)).surjective]))
      obtain ⟨O₂, hO₂, hr₂⟩ := (rich_iff h.antitone _ n _).1 hr
      rw [hA n le_rfl]
      exact (rich_iff h.antitone O n _).2 ⟨O₂, hO.trans
        (closure_minimal ((image_subset_iff.1 hOO₁).trans hO₂) isClosed_closure), hr₂⟩

/-- **Representable elements.**  An element of the division closure of the first term of the chain
is representable over `O` in the proofs exactly when the official definition applies to it with some
set of characters, whose closure contains `O`, in place of the irrational ones. -/
theorem representable_iff (hK : (⊥ : Subfield K) = ⊤) (hι : CosetIndependent ι)
    (hf : (f : MonoidAlgebra K Γ →* D).comp (of K Γ) = ι) (h : IsChain G)
    (O : Set (RealChars (G 0))) (x : D) :
    h.Representable ι O x ↔ x ∈ divClosure ι (G 0) ∧ ∃ O', O ⊆ closure O' ∧
      ∃ n, RepresentableAtOver f (fun i => h.antitone i.le_succ)
        (charHomeomorph (G 0) '' O') n x := by
  refine (exists_congr fun n => representableAt_iff hK hι hf h O n x).trans ?_
  exact ⟨fun ⟨n, hx, O', hO, hn⟩ => ⟨hx, O', hO, n, hn⟩,
    fun ⟨hx, O', hO, n, hn⟩ => ⟨n, hx, O', hO, hn⟩⟩

/-- A rich set of characters is not empty if the first term is countable. -/
theorem nonempty_of_isRich [Countable (G 0)] {hF : ∀ i, G (i + 1) ≤ G i} :
    ∀ {n} {U : Set (G n →* Multiplicative ℝ)}, IsRich hF n U → U.Nonempty
  | 0, _, h => dense_isIrrational.nonempty.mono h.2
  | n + 1, _, h =>
    have ⟨_, hφ⟩ := nonempty_of_isRich (n := n) h.2
    closure_nonempty_iff.1 ⟨_, interior_subset hφ⟩

/-- The elements which are officially representable belong to the division closure of the first term
of the chain, if it is countable. -/
theorem mem_divClosure_of_representable [Countable (G 0)] (hK : (⊥ : Subfield K) = ⊤)
    (hι : CosetIndependent ι) (hf : (f : MonoidAlgebra K Γ →* D).comp (of K Γ) = ι)
    {hF : ∀ i, G (i + 1) ≤ G i} {x : D} (hx : Representable f hF x) : x ∈ divClosure ι (G 0) := by
  obtain ⟨n, U, hU, hx⟩ := hx
  obtain ⟨φ, hφ⟩ := nonempty_of_isRich hU
  obtain ⟨ψ, rfl⟩ := (charEquiv (G n)).surjective φ
  refine (AddSubgroup.closure_le (divClosure ι (G 0)).toAddSubgroup).2 ?_
    ((representableOver_iff hK hι hf ψ x).1 ((hx n le_rfl).2 _ hφ).2)
  rintro _ ⟨g, hg, y, ⟨hy, -⟩, rfl⟩
  exact (divClosure ι (G 0)).mul_mem (map_mem_divClosure hg)
    (divClosure_mono (antitone_nat_of_succ_le hF (Nat.zero_le n)) hy)

/-- The elements which are officially representable are representable in the proofs over the set of
all characters, if the first term of the chain is countable. -/
theorem representable_of_representable [Countable (G 0)] (hK : (⊥ : Subfield K) = ⊤)
    (hι : CosetIndependent ι) (hf : (f : MonoidAlgebra K Γ →* D).comp (of K Γ) = ι)
    (h : IsChain G) {x : D} (hx : Representable f (fun i => h.antitone i.le_succ) x) :
    h.Representable ι univ x := by
  refine (representable_iff hK hι hf h univ x).2 ⟨mem_divClosure_of_representable hK hι hf hx,
    charHomeomorph (G 0) ⁻¹' {φ | IsIrrational φ}, ?_, hx.imp fun n hn => ?_⟩
  · rw [← (charHomeomorph (G 0)).preimage_closure, dense_isIrrational.closure_eq, preimage_univ]
  · rw [image_preimage_eq _ (charHomeomorph (G 0)).surjective]
    exact representableAt_iff_over.1 hn

end Chain

end Published2.Links.RFRS
