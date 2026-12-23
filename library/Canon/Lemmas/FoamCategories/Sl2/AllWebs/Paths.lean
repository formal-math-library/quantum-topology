/-
The evaluation of foams between all sl2 webs.
-/
import Canon.Lemmas.Bicategory.PresentedPathModel
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Basic

/-!
# The evaluation of foams between all webs

The colourings of the webs and the values of elementary foams on them are a path model
(`Canon.Lemmas.Bicategory.PresentedPathModel`) of the 2-category of all webs. So a combination of
foams of one degree vanishes there if and only if it evaluates to zero on every colouring.

* `FoamCat.Sl2.AllWebs.fits_act`, `FoamCat.Sl2.AllWebs.value_mem`: the path model.
* `FoamCat.Sl2.AllWebs.evaluation_foamCell`: the evaluation of a placed elementary foam.
* `FoamCat.Sl2.AllWebs.mem_ideal_iff`: the relations over the integers.
* `FoamCat.Sl2.AllWebs.relations_homogeneous`, `FoamCat.Sl2.AllWebs.relationsOver_relations`: they
  are homogeneous, and over a ring they are those over the integers.
* `FoamCat.Sl2.AllWebs.one_mem_relations`: webs into the zero object vanish.
-/

open CategoryTheory PresentedBicategory GlFoam.Brick
open Finsupp (single)
open FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] (x : Fin 2 → K)

/-- Two pigments that follow an edge have together at most two. -/
theorem Follows.natAbs_le {b : Fin 2 → ℤ} (h : ∀ p, Follows (b p) (∑ q, b q)) :
    (∑ q, b q).natAbs ≤ 2 := by
  have h₀ := h 0
  have h₁ := h 1
  simp only [Follows, Fin.sum_univ_two] at *
  rcases Int.lt_trichotomy (b 0 + b 1) 0 with hs | hs | hs
  · rw [Int.sign_eq_neg_one_of_neg hs] at h₀ h₁
    omega
  · omega
  · rw [Int.sign_eq_one_of_pos hs] at h₀ h₁
    omega

/-- Colourings are carried along the rows of a web. -/
theorem fits_act {r : Row} {z : Option Level} {a b : Pair} (h : rowStep r a b) (hb : fits z b) :
    fits (r.act z) a := by
  classical
  obtain ⟨rfl, hb, n, hn⟩ := hb
  obtain ⟨hr, ha, hab⟩ := h
  have hrow : IsRow r fun i => ∑ p, b p i := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [← hr, ← hr, ← Finset.sum_sub_distrib]
      exact Follows.natAbs_le fun p => by simpa using ha p i
    · have : r i = ∑ p, (a p i - b p i) := by
        rw [Finset.sum_sub_distrib, hr]; ring
      rw [this]
      exact Follows.natAbs_le fun p => by simpa using (hab p i).1
    · rw [← hr, ← Finset.sum_sub_distrib]
      exact Follows.natAbs_le fun p => by simpa using (hab p i).2
  refine ⟨?_, ha, ?_⟩
  · rw [Row.act, if_pos hrow]
    exact congrArg some (funext fun i => (hr i).symm)
  · obtain ⟨n', hn'⟩ : ∃ n', ∀ i < n', r i = 0 := by
      obtain ⟨n', hn'⟩ := r.support.bddBelow
      exact ⟨n', fun i hi => by
        by_contra h
        exact absurd (hn' (Finsupp.mem_support_iff.2 h)) (by omega)⟩
    refine ⟨min n n', fun i hi p => ?_⟩
    have := (hab p i).1
    simpa [hr, hn' i (by omega), hn i (by omega), Follows] using this

/-- The sum of the heights of a pair after a membrane. -/
theorem sum_raise (b : Pair) (i ε : ℤ) (S : Finset (Fin 2)) (j : ℤ) :
    ∑ p, raise b i ε S p j = ∑ p, b p j + if j = i then S.card * ε else 0 := by
  simp only [raise, Finset.sum_add_distrib]
  by_cases hj : j = i
  · simp [hj, Finset.sum_ite_mem]
  · simp [hj]

/-- A pair above a repeated level is the one below it. -/
theorem rowStep_zero {a b : Pair} (h : rowStep 0 a b) : a = b := by
  funext p i
  have := (h.2.2 p i).1
  rw [h.1 i] at this
  simp only [Follows, Finsupp.coe_zero, Pi.zero_apply, add_zero, sub_self, Int.sign_zero,
    or_self] at this
  omega

/-- A colouring can be repeated. -/
theorem rowStep_zero_self {b : Pair} (h : IsColouring b) : rowStep 0 b b :=
  ⟨by simp, h, fun p i => ⟨by simp [Follows], by simpa using h p (i + 1)⟩⟩

/-- **The value of an elementary foam** on a colouring of its lower web is a combination of
colourings of its upper web that agree at both ends. -/
theorem value_mem {s t : List Row} (p : Piece s t) {z : Option Level} {u : List Pair}
    (hu : IsPath fits rowStep z s u) : value x p u ∈ Finsupp.supported K K
      {v | IsChain rowStep t v ∧ v.head? = u.head? ∧ v.getLast? = u.getLast?} := by
  classical
  have key : ∀ (v : List Pair) (c : K), IsChain rowStep t v → v.head? = u.head? →
      v.getLast? = u.getLast? → single v c ∈ Finsupp.supported K K
        {v | IsChain rowStep t v ∧ v.head? = u.head? ∧ v.getLast? = u.getLast?} :=
    fun v c h₁ h₂ h₃ => Finsupp.single_mem_supported K c ⟨h₁, h₂, h₃⟩
  obtain ⟨hc, b, hb, hfit⟩ := hu
  cases p with
  | sphere => exact key _ _ hc rfl rfl
  | dot i =>
    obtain ⟨b, rfl⟩ := hc
    exact key _ _ ⟨b, rfl⟩ rfl rfl
  | rowDot r i t =>
    obtain ⟨a, b, _, rfl, h, b', hb'⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hb'
    exact key _ _ ⟨a, b, [], rfl, h, b, rfl⟩ rfl rfl
  | stretch =>
    obtain ⟨b, rfl⟩ := hc
    obtain rfl : b = _ := by simpa using hb
    exact key _ _ ⟨b, b, [], rfl, rowStep_zero_self hfit.2.1, b, rfl⟩ rfl rfl
  | shrink =>
    obtain ⟨a, b, _, rfl, h, b', hb'⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hb'
    obtain rfl := rowStep_zero h
    exact key _ _ ⟨a, rfl⟩ rfl rfl
  | membrane r' r i c =>
    obtain ⟨a, b, _, rfl, hab, b', d, _, hb', hbd, d', hd'⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hb'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hd'
    refine Submodule.sum_mem _ fun S _ => ?_
    split_ifs with h
    · obtain ⟨hS, h₁, h₂⟩ := h
      have hc : (S.card * c.sign : ℤ) = c := by rw [hS, mul_comm, Int.sign_mul_natAbs]
      refine key _ _ ⟨a, _, _, rfl, ⟨fun j => ?_, h₁⟩, _, d, [], rfl, ⟨fun j => ?_, h₂⟩, d, rfl⟩
        rfl rfl
      · rw [hab.1, sum_raise, hc]
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      · rw [sum_raise, hbd.1, hc]
        rcases eq_or_ne j i with rfl | hj
        · simp [add_assoc]
        · simp [hj]
    · exact zero_mem _

/-! ### Placed elementary foams -/

section Cells

variable {z : Option Level} {k : Type} [CommRing k]

/-- A placed elementary foam goes from the web below it to the web above it. -/
theorem foamCell_mem_cells (u : List Row) {s t : List Row} (p : Piece s t) (v : List Row) :
    foamCell z u p v k ∈ cells k Row.act Gen.reg Gen.dom Gen.cod z (u ++ s ++ v) (u ++ t ++ v) := by
  unfold foamCell
  rcases hv : wordAct Row.act v z with _ | h
  · exact zero_mem _
  · dsimp only
    split_ifs with hp
    · exact ι_mem_cells (isDiag_cons_iff.2 ⟨hv.symm, hp.2.1, rfl, isDiag_nil_iff.2 rfl⟩)
    · exact zero_mem _

/-- A placed elementary foam has the degree of the elementary foam. -/
theorem foamCell_mem_homogeneousPart {u : List Row} {s t : List Row} {p : Piece s t} {v : List Row}
    {d : ℤ} (h : ∀ l, wordAct Row.act v z = some l → p.degree l = d) :
    foamCell z u p v k ∈ PreCell.homogeneousPart k Gen.degree d := by
  unfold foamCell
  rcases hv : wordAct Row.act v z with _ | l
  · exact zero_mem _
  · dsimp only
    split_ifs with hp
    · exact mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (h l hv)
    · exact zero_mem _

/-- A placed elementary foam over the integers, read over `k`. -/
theorem toRing_foamCell (u : List Row) {s t : List Row} (p : Piece s t) (v : List Row) :
    toRing k (foamCell z u p v) = foamCell z u p v k := by
  unfold foamCell
  rcases wordAct Row.act v z with _ | h
  · exact map_zero _
  · dsimp only
    split_ifs
    · exact toRing_ι k _
    · exact map_zero _

/-- Writing rows around a placed elementary foam. -/
theorem whisk_foamCell (u v u' : List Row) {s t : List Row} (p : Piece s t) (v' : List Row) :
    whisk k u v (foamCell (wordAct Row.act v z) u' p v' k) =
      foamCell z (u ++ u') p (v' ++ v) k := by
  unfold foamCell
  rw [wordAct_append]
  rcases wordAct Row.act v' (wordAct Row.act v z) with _ | h
  · exact map_zero _
  · dsimp only
    split_ifs
    · exact whisk_ι _ _ _
    · exact map_zero _

end Cells

/-! ### The relations -/

section Relations

variable {z : Option Level} {u v : List Row} {σ : Cell}

/-- The elementary foams send colourings of the lower web to combinations of colourings of the upper
one. -/
theorem value_gen_mem (g : Gen) (s : List Pair) (hs : IsPath fits rowStep g.reg g.dom s) :
    value x g.1.2.2.2 s ∈ Finsupp.supported K K
      {t | IsChain rowStep g.cod t ∧ t.head? = s.head? ∧ t.getLast? = s.getLast?} :=
  value_mem x g.1.2.2.2 hs

/-- The evaluation of a product: the first factor acts first. -/
theorem evaluation_mul (c d : Cell) :
    evaluation x (c * d) = evaluation x d ∘ₗ evaluation x c :=
  pathOp_mul _ c d

/-- The evaluation of a placed elementary foam is its value on the levels between its two words. -/
theorem evaluation_foamCell {u s t v : List Row} {p : Piece s t} {h : Level}
    (hv : wordAct Row.act v z = some h) (hp : p.IsFoam h) {b c d : List Pair}
    (hb : b.length = u.length) (hd : d.length = v.length) :
    evaluation x (foamCell z u p v) (single (b ++ c ++ d) 1) = embed K b d (value x p c) := by
  rw [foamCell, hv]
  dsimp only
  rw [dif_pos hp, evaluation, pathOp_ι]
  exact labelOp_single_context _ _ hb hd

/-- A web with a colouring does not end at the zero object. -/
theorem wordAct_of_isPath {b : Pair} {s : List Pair} (h : IsPath fits rowStep z u (b :: s)) :
    wordAct Row.act u z = some fun i => ∑ p, b p i := by
  obtain ⟨hc, e, he, hfit⟩ := h
  exact (hc.ok_head (fun _ _ _ _ => fits_act) he hfit).1

/-- The evaluation of a placed elementary foam on a colouring of its lower web. -/
theorem evaluation_foamCell_of_isPath {s t : List Row} {p : Piece s t} {b c d : List Pair}
    (hs : IsPath fits rowStep z (u ++ s ++ v) (b ++ c ++ d)) (hb : b.length = u.length)
    (hd : d.length = v.length)
    (hp : ∀ h, (wordAct Row.act s (some h)).isSome →
      wordAct Row.act s (some h) = wordAct Row.act t (some h) → p.IsFoam h) :
    evaluation x (foamCell z u p v) (single (b ++ c ++ d) 1) = embed K b d (value x p c) := by
  obtain ⟨b', c', d', e, hb', hd', hc, -⟩ := hs.exists_context fun _ _ _ _ => fits_act
  obtain ⟨e', rfl⟩ := List.append_inj' e (hd.trans hd'.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e' (hb.trans hb'.symm)
  rcases hv : wordAct Row.act v z with _ | h
  · obtain ⟨-, e, -, hfit⟩ := hc
    rw [hv] at hfit
    exact absurd hfit.1 (by simp)
  · by_cases h0 : value x p c = 0
    · by_cases hf : p.IsFoam h
      · exact evaluation_foamCell x hv hf hb hd
      · rw [h0, map_zero, foamCell, hv]
        dsimp only
        rw [dif_neg hf, evaluation, map_zero, LinearMap.zero_apply]
    · refine evaluation_foamCell x hv ?_ hb hd
      rw [hv] at hc
      obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.2 h0
      obtain ⟨h₁, h₂, h₃⟩ := value_mem x p hc hw
      obtain ⟨a, c, rfl⟩ := hc.1.exists_cons
      obtain ⟨a', w, rfl⟩ := h₁.exists_cons
      obtain rfl : a' = a := by simpa using h₂
      have e₁ := wordAct_of_isPath hc
      have e₂ := wordAct_of_isPath ⟨h₁, h₃ ▸ hc.2⟩
      exact hp h (by rw [e₁]; rfl) (e₁.trans e₂.symm)

/-- Combinations of foams send combinations of colourings of the lower web to those of the upper
one. -/
theorem evaluation_mem_paths (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v)
    {w : List Pair →₀ K} (hw : w ∈ Finsupp.supported K K {s | IsPath fits rowStep z u s}) :
    evaluation x σ w ∈ Finsupp.supported K K {s | IsPath fits rowStep z v s} :=
  pathOp_mem_paths (fun _ _ _ _ => fits_act) (value_gen_mem x) hσ hw

/-- The evaluation of the consequences of relations that evaluate to zero. -/
theorem evaluation_eq_zero {R : Option Level → List Row → List Row → Set Cell}
    (hR : ∀ z u v, ∀ ρ ∈ R z u v, ∀ s, IsPath fits rowStep z u s →
      evaluation x ρ (single s 1) = 0)
    (h : σ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod R z u v) {s : List Pair}
    (hs : IsPath fits rowStep z u s) : evaluation x σ (single s 1) = 0 :=
  pathOp_eq_zero_of_mem_ideal (fun _ _ _ _ => fits_act) (value_gen_mem x)
    (fun z u v ρ hρ _ s => hR z u v ρ hρ s) h (Finsupp.single_mem_supported _ 1 hs)

/-- **A combination of foams of one degree is a relation** if and only if it evaluates to zero on
every colouring of its lower web. -/
theorem mem_ideal_iff (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v) {d : ℤ}
    (hd : σ ∈ PreCell.homogeneousPart ℤ Gen.degree d) :
    σ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) z u v ↔
      ∀ s, IsPath fits rowStep z u s → evaluation oppositeVars σ (single s 1) = 0 := by
  refine ⟨fun h s hs => evaluation_eq_zero oppositeVars ?_ h hs, fun h =>
    mem_ideal_of_mem (.inl ⟨σ, hσ, ⟨d, hd⟩, h, toRing_int σ⟩) hσ⟩
  rintro z u v ρ (⟨σ, -, -, h, rfl⟩ | ⟨h, -⟩)
  · rwa [toRing_int]
  · exact h.elim

/-- The relations are homogeneous. -/
theorem relations_homogeneous {Z : Prop} {k : Type} [CommRing k] {ρ : Cell k}
    (hρ : ρ ∈ relations Z z u v) : ∃ d, ρ ∈ PreCell.homogeneousPart k Gen.degree d := by
  obtain ⟨σ, -, ⟨d, hd⟩, -, rfl⟩ | ⟨-, -, -, rfl⟩ := hρ
  · exact ⟨d, toRing_mem_homogeneousPart hd⟩
  · exact ⟨4, foamCell_mem_homogeneousPart fun _ _ => rfl⟩

/-- The relations over `k` are the integral ones. -/
theorem relationsOver_relations {Z : Prop} {k : Type} [CommRing k] :
    relationsOver k Row.act Gen.reg Gen.dom Gen.cod (relations Z) = relations Z := by
  funext z u v
  ext ρ
  constructor
  · rintro ⟨_, ⟨⟨σ, hσ, hd, h, rfl⟩ | ⟨hZ, rfl, rfl, rfl⟩, -⟩, rfl⟩
    · exact .inl ⟨σ, hσ, hd, h, by rw [toRing_int]⟩
    · exact .inr ⟨hZ, rfl, rfl, toRing_foamCell _ _ _⟩
  · rintro (⟨σ, hσ, hd, h, rfl⟩ | ⟨hZ, rfl, rfl, rfl⟩)
    · exact ⟨σ, ⟨.inl ⟨σ, hσ, hd, h, toRing_int σ⟩, hσ⟩, rfl⟩
    · exact ⟨_, ⟨.inr ⟨hZ, rfl, rfl, rfl⟩, foamCell_mem_cells [] .sphere []⟩,
        toRing_foamCell _ _ _⟩

/-- A web into the zero object has no colourings, so its identity is zero. -/
theorem one_mem_relations {Z : Prop} {k : Type} [CommRing k] (h : wordAct Row.act u z = none) :
    (1 : Cell k) ∈ relations Z z u u := by
  refine .inl ⟨1, one_mem_cells z u, ⟨0, one_mem_homogeneousPart⟩, fun s hs => ?_, map_one _⟩
  obtain ⟨hc, e, he, hfit⟩ := hs
  obtain ⟨c, t, rfl⟩ := hc.exists_cons
  have := hc.ok_head (fun _ _ _ _ => fits_act) he hfit
  rw [h] at this
  exact absurd this.1 (by simp)

end Relations

end FoamCat.Sl2.AllWebs
