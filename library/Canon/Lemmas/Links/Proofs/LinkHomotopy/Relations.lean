/-
The relations of the chord generators are the defining relations of the group of string links.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Criterion
import Canon.Lemmas.Links.Braid.PureRelations
import Canon.Lemmas.Links.Proofs.LinkHomotopy.Square
import Canon.Published.LinkHomotopy.Relations

/-!
# The relations of the chord generators

The relations `LinkHomotopy.HasRelations p f` ask of elements `f j k`, `k < j`, of a group that the
words which give the conjugates of the chord generators `LinkHomotopy.gen p j k` give the conjugates
of the `f j k` as well.  `Published.LinkHomotopy.StringLinkRelations` lists such words: the defining
relations of the group of string links up to link homotopy.  The two agree over all points of the
circle, since the chord generators satisfy the listed relations in the counterclockwise order of the
points.  Off the circle the chord generators are one by convention, and the first notion is weaker.

## Main results

* `IsCcw.stringLinkRelations`: the chord generators satisfy the defining relations.
* `hasRelations_iff`: the two notions agree over the points of the circle.
* `IsCcw.hasRelations_iff`: they agree without renumbering for points in counterclockwise order,
  for example for the rational points, by `isCcw_stdPoints`.
* `hasRelations_iff_of_not_onCircle`, `exists_hasRelations_not_stringLinkRelations`: the first
  notion off the circle, and an example in which it is weaker.
-/

open Set Function Metric
open scoped Real
open DiscStringLink (openDisc centres)

noncomputable section

namespace Published.Links.LinkHomotopyRelations

open _root_.LinkHomotopy

variable {m n : ℕ} {p : Fin n ↪ openDisc} {q : Fin m ↪ openDisc}

/-- Relations over few points in counterclockwise order hold over many. -/
theorem IsCcw.exists_hom (hq : IsCcw q) (hp : IsCcw p) {f : Fin m → Fin n} (hf : StrictMono f) :
    ∃ φ : ConfigClass q →* ConfigClass p, ∀ a b, a ≠ b → φ (gen q a b) = gen p (f a) (f b) := by
  obtain ⟨s, hs⟩ := exists_embedHom hp.onCircle ⟨f, hf.injective⟩ hf
  obtain ⟨h, hh⟩ := hq.carriesGen (hp.trans (f := ⟨f, hf.injective⟩) hf)
  exact ⟨s.comp h, fun a b hab => by rw [MonoidHom.comp_apply, hh a b hab, hs a b hab]; rfl⟩

/-- The last of four strands runs around the others. -/
theorem IsCcw.commute_four (hp : IsCcw p) {r i s j : Fin n} (h1 : r < i) (h2 : i < s) (h3 : s < j) :
    Commute (gen p j r * gen p j i * gen p j s) (gen p i r) ∧
      Commute (gen p j r * gen p j i * gen p j s) (gen p s r) ∧
        Commute (gen p j r * gen p j i * gen p j s) (gen p s i) := by
  have hf : StrictMono ![r, i, s, j] := Fin.strictMono_iff_lt_succ.2 fun a => by
    fin_cases a
    exacts [h1, h2, h3]
  obtain ⟨φ, hφ⟩ := isCcw_square.exists_hom hp hf
  have key : ∀ a b : Fin 4, a ≠ b → a ≠ 3 → b ≠ 3 →
      Commute (gen p j r * gen p j i * gen p j s) (gen p (![r, i, s, j] a) (![r, i, s, j] b)) :=
    fun a b hab ha hb => by
      have h := (commute_square hab ha hb).map φ
      rwa [map_mul, map_mul, hφ 3 0 (by decide), hφ 3 1 (by decide), hφ 3 2 (by decide),
        hφ a b hab] at h
  exact ⟨key 1 0 (by decide) (by decide) (by decide), key 2 0 (by decide) (by decide) (by decide),
    key 2 1 (by decide) (by decide) (by decide)⟩

/-- The last of three strands runs around the others. -/
theorem IsCcw.commute_three (hp : IsCcw p) {r s j : Fin n} (h1 : r < s) (h2 : s < j) :
    Commute (gen p j r * gen p j s) (gen p s r) := by
  let g : Fin 3 ↪ Fin 4 := ⟨![0, 1, 3], by decide⟩
  have hg : StrictMono g := by
    show StrictMono ![(0 : Fin 4), 1, 3]
    decide
  have hf : StrictMono ![r, s, j] := Fin.strictMono_iff_lt_succ.2 fun a => by
    fin_cases a
    exacts [h1, h2]
  have hc := isCcw_square.onCircle
  have h := (commute_square (i := 1) (j := 0) (by decide) (by decide) (by decide)).map
    (restrictHom g)
  have e : ∀ a b : Fin 3, a ≠ b →
      restrictHom g (gen square (g a) (g b)) = gen (g.trans square) a b :=
    fun a b hab => restrictHom_gen hc g hab
  rw [map_mul, map_mul, restrictHom_gen_eq_one hc g (j := 3) (k := 2) (by decide)
    (Or.inr (by rintro ⟨a, ha⟩; revert a; decide)), mul_one] at h
  obtain ⟨φ, hφ⟩ := (isCcw_square.trans hg).exists_hom hp hf
  replace h := (show Commute (gen (g.trans square) 2 0 * gen (g.trans square) 2 1)
    (gen (g.trans square) 1 0) by
      rw [← e 2 0 (by decide), ← e 2 1 (by decide), ← e 1 0 (by decide)]; exact h).map φ
  rwa [map_mul, hφ 2 0 (by decide), hφ 2 1 (by decide), hφ 1 0 (by decide)] at h

/-- Three points stay in counterclockwise order when the first becomes the last. -/
theorem IsCcw.rotate {p : Fin 3 ↪ openDisc} (hp : IsCcw p) :
    IsCcw ((finRotate 3).toEmbedding.trans p) := by
  obtain ⟨θ, h1, h2, h3⟩ := hp
  have a : θ 0 < θ 1 := h1 (by decide)
  have b : θ 1 < θ 2 := h1 (by decide)
  have c := h2 2 0
  refine ⟨![θ 1, θ 2, θ 0 + 2 * π], Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i j => ?_,
    fun i => ?_⟩
  · fin_cases i
    exacts [b, c]
  · fin_cases i <;> fin_cases j <;> simp <;> linarith [Real.pi_pos]
  · refine (h3 (finRotate 3 i)).trans ?_
    fin_cases i
    exacts [rfl, rfl, (periodic_circleMap 0 (1 / 2) (θ 0)).symm]

/-- The first of three strands runs around the others. -/
theorem IsCcw.commute_three' (hp : IsCcw p) {r s j : Fin n} (h1 : r < s) (h2 : s < j) :
    Commute (gen p s r * gen p j r) (gen p j s) := by
  have hf : StrictMono ![r, s, j] := Fin.strictMono_iff_lt_succ.2 fun a => by
    fin_cases a
    exacts [h1, h2]
  set q := (⟨![r, s, j], hf.injective⟩ : Fin 3 ↪ Fin n).trans p with hq'
  have hq : IsCcw q := hp.trans hf
  have e : ∀ a b : Fin 3, a ≠ b → restrictHom (finRotate 3).toEmbedding
      (gen q (finRotate 3 a) (finRotate 3 b)) = gen ((finRotate 3).toEmbedding.trans q) a b :=
    fun a b hab => restrictHom_gen hq.onCircle (finRotate 3).toEmbedding hab
  have h := hq.rotate.commute_three (r := 0) (s := 1) (j := 2) (by decide) (by decide)
  rw [← e 2 0 (by decide), ← e 2 1 (by decide), ← e 1 0 (by decide), ← map_mul] at h
  replace h := Commute.of_map (restrictHom_equiv_injective (finRotate 3)) h
  obtain ⟨φ, hφ⟩ := exists_embedHom hp.onCircle ⟨![r, s, j], hf.injective⟩ hf
  replace h := (show Commute (gen q 0 1 * gen q 0 2) (gen q 2 1) from h).map φ
  rw [map_mul, hφ 0 1 (by decide), hφ 0 2 (by decide), hφ 2 1 (by decide)] at h
  rw [gen_comm hp.onCircle s r, gen_comm hp.onCircle j r]
  exact h

/-- Conjugation by an element fixes what commutes with it. -/
theorem inv_mul_mul_of_commute {G : Type*} [Group G] {x a : G} (h : Commute x a) :
    a⁻¹ * x * a = x := by
  rw [mul_assoc, h.eq, inv_mul_cancel_left]

/-- **The chord generators satisfy the defining relations of the pure braid group.** -/
theorem IsCcw.pureBraidRelations (hp : IsCcw p) :
    Published.Braid.PureBraidRelations fun i j => gen p j i := by
  have hright : ∀ {r s j : Fin n}, r < s → s < j →
      (gen p s r)⁻¹ * gen p j s * gen p s r = gen p j r * gen p j s * (gen p j r)⁻¹ :=
    fun {r s j} h1 h2 => by
      have h := (hp.commute_three' h1 h2).eq
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul,
        ← mul_assoc (gen p s r), h]
  have hleft : ∀ {r s j : Fin n}, r < s → s < j → (gen p s r)⁻¹ * gen p j r * gen p s r =
      gen p j r * gen p j s * gen p j r * (gen p j r * gen p j s)⁻¹ := fun {r s j} h1 h2 => by
    have h := inv_mul_mul_of_commute (hp.commute_three h1 h2)
    calc (gen p s r)⁻¹ * gen p j r * gen p s r
        = (gen p s r)⁻¹ * (gen p j r * gen p j s) * gen p s r *
          ((gen p s r)⁻¹ * gen p j s * gen p s r)⁻¹ := by group
      _ = _ := by rw [h, hright h1 h2]; group
  refine ⟨fun {r s i j} h1 h2 h3 => ?_, fun {r s i j} h1 h2 h3 => ?_, hright, hleft,
    fun {r s i j} h1 h2 h3 => ?_⟩
  · have h := (hp.commute_three h1 (h2.trans h3)).inv_left.mul_left (hp.commute_four h1 h2 h3).1
    rw [inv_mul_cancel_left] at h
    exact inv_mul_mul_of_commute h
  · have h := (hp.commute_four h1 h2 h3).2.2.mul_left (hp.commute_three h2 h3).inv_left
    rw [mul_assoc (gen p j i), mul_inv_cancel_right] at h
    exact inv_mul_mul_of_commute h
  · have h := inv_mul_mul_of_commute (hp.commute_four h1 h2 h3).2.1
    calc (gen p s r)⁻¹ * gen p j i * gen p s r
        = ((gen p s r)⁻¹ * gen p j r * gen p s r)⁻¹ *
          ((gen p s r)⁻¹ * (gen p j r * gen p j i * gen p j s) * gen p s r) *
          ((gen p s r)⁻¹ * gen p j s * gen p s r)⁻¹ := by group
      _ = _ := by rw [h, hright (h1.trans h2) h3, hleft (h1.trans h2) h3]; group

/-- The relations in a product of groups. -/
theorem pureBraidRelations_prod {G H : Type*} [Group G] [Group H] {x : Fin n → Fin n → G}
    {y : Fin n → Fin n → H} (hx : Published.Braid.PureBraidRelations x)
    (hy : Published.Braid.PureBraidRelations y) :
    Published.Braid.PureBraidRelations fun i j => (x i j, y i j) where
  of_lt h1 h2 h3 := Prod.ext (hx.of_lt h1 h2 h3) (hy.of_lt h1 h2 h3)
  of_nested h1 h2 h3 := Prod.ext (hx.of_nested h1 h2 h3) (hy.of_nested h1 h2 h3)
  of_eq_right h1 h2 := Prod.ext (hx.of_eq_right h1 h2) (hy.of_eq_right h1 h2)
  of_eq_left h1 h2 := Prod.ext (hx.of_eq_left h1 h2) (hy.of_eq_left h1 h2)
  of_between h1 h2 h3 := Prod.ext (hx.of_between h1 h2 h3) (hy.of_between h1 h2 h3)

/-- Earlier elements normalise the subgroup generated by the elements of a strand. -/
theorem conj_mem_row {G : Type*} [Group G] {x : Fin n → Fin n → G}
    (hx : Published.Braid.PureBraidRelations x) {r s j i : Fin n} (hrs : r < s) (hsj : s < j)
    (hij : i < j) :
    x r s * x i j * (x r s)⁻¹ ∈ Subgroup.closure ((fun k => x k j) '' Iio j) := by
  set R := Subgroup.closure ((fun k => x k j) '' Iio j)
  have hR : ∀ k, k < j → x k j ∈ R := fun k hk => Subgroup.subset_closure ⟨k, hk, rfl⟩
  have hr := hR r (hrs.trans hsj)
  have hs := hR s hsj
  -- the conjugates of the elements of the two strands that turn about each other
  have key : ∀ {a b c : G}, a⁻¹ * c * a = b * c * b⁻¹ → a⁻¹ * b * a = b * c * b * (b * c)⁻¹ →
      a * b * a⁻¹ = c⁻¹ * b * c ∧ a * c * a⁻¹ = (a * b * a⁻¹)⁻¹ * b * c := fun {a b c} h1 h2 => by
    have h3 : ∀ {B C b c : G}, c = B * C * B⁻¹ → b = B * C * B * (B * C)⁻¹ →
        B = c⁻¹ * b * c ∧ C = B⁻¹ * b * c := by
      rintro B C _ _ rfl rfl
      constructor <;> group
    refine h3 ?_ ?_
    · calc c = a * (a⁻¹ * c * a) * a⁻¹ := by group
        _ = _ := by rw [h1]; group
    · calc b = a * (a⁻¹ * b * a) * a⁻¹ := by group
        _ = _ := by rw [h2]; group
  obtain ⟨e1, e2⟩ := key (hx.of_eq_right hrs hsj) (hx.of_eq_left hrs hsj)
  have m1 : x r s * x r j * (x r s)⁻¹ ∈ R := e1 ▸ mul_mem (mul_mem (inv_mem hs) hr) hs
  have m2 : x r s * x s j * (x r s)⁻¹ ∈ R := e2 ▸ mul_mem (mul_mem (inv_mem m1) hr) hs
  have hfix : (x r s)⁻¹ * x i j * x r s = x i j → x r s * x i j * (x r s)⁻¹ ∈ R := fun h => by
    rw [← h]
    simpa [mul_assoc] using hR i hij
  rcases lt_trichotomy i r with h | rfl | h
  · exact hfix (hx.of_nested h hrs hsj)
  · exact m1
  rcases lt_trichotomy i s with h' | rfl | h'
  · set B := x r s * x r j * (x r s)⁻¹
    set C := x r s * x s j * (x r s)⁻¹
    have hu : B * C * B⁻¹ * C⁻¹ ∈ R := mul_mem (mul_mem (mul_mem m1 m2) (inv_mem m1)) (inv_mem m2)
    have e : x r s * x i j * (x r s)⁻¹ = (B * C * B⁻¹ * C⁻¹)⁻¹ * x i j * (B * C * B⁻¹ * C⁻¹) := by
      calc x r s * x i j * (x r s)⁻¹
          = (B * C * B⁻¹ * C⁻¹)⁻¹ * (x r s * (x r j * x s j * (x r j)⁻¹ * (x s j)⁻¹ * x i j *
              (x r j * x s j * (x r j)⁻¹ * (x s j)⁻¹)⁻¹) * (x r s)⁻¹) *
                (B * C * B⁻¹ * C⁻¹) := by simp only [B, C]; group
        _ = _ := by rw [← hx.of_between h h' hsj]; group
    exact e ▸ mul_mem (mul_mem (inv_mem hu) (hR i hij)) hu
  · exact m2
  · exact hfix (hx.of_lt hrs h' hij)

/-- The elements of a strand in two forms. -/
theorem row_eq {G : Type*} (x : Fin n → G) (j : Fin n) :
    {y | ∃ k < j, y = x k} = x '' Iio j := by
  ext y
  simp [eq_comm]

/-- **The chord generators satisfy the defining relations of the group of string links.** -/
theorem IsCcw.stringLinkRelations (hp : IsCcw p) :
    Published.LinkHomotopy.StringLinkRelations fun i j => gen p j i where
  toPureBraidRelations := hp.pureBraidRelations
  commute_conj {i j} hij g hg := by
    rw [row_eq] at hg
    exact (hasRelations_gen hp.onCircle).commute j i hij g hg

/-- The relations only see the elements of pairs in order. -/
theorem stringLinkRelations_congr {G : Type*} [Group G] {x y : Fin n → Fin n → G}
    (h : Published.LinkHomotopy.StringLinkRelations x) (hxy : ∀ i j, i < j → x i j = y i j) :
    Published.LinkHomotopy.StringLinkRelations y where
  toPureBraidRelations := h.toPureBraidRelations.congr hxy
  commute_conj {i j} hij g hg := by
    rw [← hxy i j hij]
    refine h.commute_conj hij g ?_
    rwa [row_eq fun k => x k j, image_congr (show ∀ k ∈ Iio j, x k j = y k j from
      fun k hk => hxy k j hk), ← row_eq]

/-- Homomorphisms carry the relations along. -/
theorem stringLinkRelations_map {G H : Type*} [Group G] [Group H] {x : Fin n → Fin n → G}
    (h : Published.LinkHomotopy.StringLinkRelations x) (φ : G →* H) :
    Published.LinkHomotopy.StringLinkRelations fun i j => φ (x i j) where
  toPureBraidRelations := h.toPureBraidRelations.map φ
  commute_conj {i j} hij g hg := by
    rw [row_eq fun k => φ (x k j), ← image_image φ fun k => x k j, ← MonoidHom.map_closure,
      ← row_eq] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    simpa using (h.commute_conj hij g hg).map φ

/-- Over points in counterclockwise order a family has the relations `LinkHomotopy.HasRelations`
exactly when it satisfies `Published.LinkHomotopy.StringLinkRelations`. -/
theorem IsCcw.hasRelations_iff (hp : IsCcw p) {Q : Type*} [Group Q] {f : Fin n → Fin n → Q} :
    HasRelations p f ↔ Published.LinkHomotopy.StringLinkRelations fun i j => f j i := by
  refine ⟨fun h => ?_, fun h => ⟨fun m i hi g hg => ?_, fun j k m l hk hj hl => ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := h.exists_hom hp.onCircle
    exact stringLinkRelations_congr (stringLinkRelations_map hp.stringLinkRelations φ)
      fun i j hij => hφ j i hij
  · refine h.commute_conj hi g ?_
    rwa [row_eq]
  · have hmem := conj_mem_row (pureBraidRelations_prod hp.pureBraidRelations
      h.toPureBraidRelations) hk hj hl
    let F : FreeGroup (Fin n) →* ConfigClass p × Q := FreeGroup.lift fun i => (gen p m i, f m i)
    have hF : ∀ w, F w = (FreeGroup.lift (gen p m) w, FreeGroup.lift (f m) w) := fun w =>
      DFunLike.congr_fun (FreeGroup.ext_hom F
        ((FreeGroup.lift (gen p m)).prod (FreeGroup.lift (f m))) fun i => by simp [F]) w
    rw [show (fun i => (gen p m i, f m i)) '' Iio m = F '' (FreeGroup.of '' Iio m) by
      simp [image_image, F], ← MonoidHom.map_closure] at hmem
    obtain ⟨w, hw, e⟩ := hmem
    rw [hF] at e
    exact ⟨w, hw, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- Over points of the circle the relations hold exactly for the images of the generators. -/
theorem hasRelations_iff_exists_hom (hp : OnCircle p) {Q : Type*} [Group Q]
    {f : Fin n → Fin n → Q} : HasRelations p f ↔
      ∃ φ : ConfigClass p →* Q, ∀ j k, k < j → φ (gen p j k) = f j k := by
  refine ⟨fun h => h.exists_hom hp, ?_⟩
  rintro ⟨φ, hφ⟩
  have h := (hasRelations_gen hp).map φ
  have hrow : ∀ m, EqOn (fun i => φ (gen p m i)) (f m) (Iio m) := fun m i hi => hφ m i hi
  refine ⟨fun m i hi g hg => ?_, fun j k m l hk hj hl => ?_⟩
  · rw [← hφ m i hi]
    exact h.commute m i hi g (by rwa [image_congr (hrow m)])
  · obtain ⟨w, hw, e1, e2⟩ := h.conj j k m l hk hj hl
    refine ⟨w, hw, e1, ?_⟩
    rw [← hφ j k hk, ← hφ m l hl, e2]
    refine MonoidHom.eqOn_closure ?_ hw
    rintro _ ⟨i, hi, rfl⟩
    simpa using hrow m hi

/-- Renumbering the points is an isomorphism of the classes. -/
theorem restrictHom_equiv_surjective (hp : OnCircle p) (σ : Equiv.Perm (Fin n)) :
    Surjective (restrictHom (p := p) σ.toEmbedding) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_gens_eq_top (hp.trans σ.toEmbedding),
    Subgroup.closure_le]
  rintro _ ⟨j, k, hkj, rfl⟩
  exact ⟨_, restrictHom_gen hp σ.toEmbedding hkj.ne'⟩

/-- Points of the circle are in counterclockwise order after a renumbering. -/
theorem exists_isCcw (hp : OnCircle p) :
    ∃ σ : Equiv.Perm (Fin n), IsCcw (σ.toEmbedding.trans p) := by
  have hn : ∀ i, centres p i = circleMap 0 (1 / 2) (centres p i).arg := fun i => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (centres p i), hp i]
    rw [circleMap_zero]
  let θ : Fin n → ℝ := fun i => (centres p i).arg
  have hinj : Injective θ := fun i j e => centres_injective p <| by
    rw [hn i, hn j]
    exact congrArg _ e
  refine ⟨Tuple.sort θ, θ ∘ Tuple.sort θ, (Tuple.monotone_sort θ).strictMono_of_injective
    (hinj.comp (Tuple.sort θ).injective), fun i j => ?_, fun i => hn _⟩
  have h1 := Complex.arg_le_pi (centres p (Tuple.sort θ i))
  have h2 := Complex.neg_pi_lt_arg (centres p (Tuple.sort θ j))
  simp only [θ, comp_apply]
  linarith

/-- **The relations `LinkHomotopy.HasRelations p f` are the defining relations
`Published.LinkHomotopy.StringLinkRelations`** for all points `p` of the circle, when the elements
`f j k`, `k < j`, are numbered in the counterclockwise order `σ` of the points.  Every family of
points of the circle has such an order, by `exists_isCcw`. -/
theorem hasRelations_iff (σ : Equiv.Perm (Fin n)) (hσ : IsCcw (σ.toEmbedding.trans p))
    {Q : Type*} [Group Q] {f : Fin n → Fin n → Q} :
    HasRelations p f ↔ Published.LinkHomotopy.StringLinkRelations fun i j =>
      f (max (σ i) (σ j)) (min (σ i) (σ j)) := by
  have hp : OnCircle p := fun i =>
    (congrArg (fun j => ‖centres p j‖) (σ.apply_symm_apply i)).symm.trans (hσ.onCircle (σ.symm i))
  have h := hσ.hasRelations_iff (f := fun i j => f (max (σ j) (σ i)) (min (σ j) (σ i)))
  rw [← h, hasRelations_iff_exists_hom hp, hasRelations_iff_exists_hom hσ.onCircle]
  have hgen : ∀ j k, j ≠ k → restrictHom σ.toEmbedding (gen p (σ j) (σ k)) =
      gen (σ.toEmbedding.trans p) j k := fun j k hjk => restrictHom_gen hp σ.toEmbedding hjk
  constructor
  · rintro ⟨φ, hφ⟩
    let e := MulEquiv.ofBijective (restrictHom (p := p) σ.toEmbedding)
      ⟨restrictHom_equiv_injective σ, restrictHom_equiv_surjective hp σ⟩
    refine ⟨φ.comp e.symm.toMonoidHom, fun j k hkj => ?_⟩
    have he : e.symm (gen (σ.toEmbedding.trans p) j k) = gen p (σ j) (σ k) := by
      rw [MulEquiv.symm_apply_eq]
      exact (hgen j k hkj.ne').symm
    show φ (e.symm _) = _
    rw [he]
    rcases lt_or_gt_of_ne (σ.injective.ne hkj.ne) with h | h
    · rw [max_eq_right h.le, min_eq_left h.le, hφ _ _ h]
    · rw [max_eq_left h.le, min_eq_right h.le, gen_comm hp, hφ _ _ h]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.comp (restrictHom σ.toEmbedding), fun j k hkj => ?_⟩
    obtain ⟨j, rfl⟩ := σ.surjective j
    obtain ⟨k, rfl⟩ := σ.surjective k
    have hjk : j ≠ k := fun e => hkj.ne' (congrArg σ e)
    rw [MonoidHom.comp_apply, hgen j k hjk]
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [gen_comm hσ.onCircle, hφ _ _ h, max_eq_left hkj.le, min_eq_right hkj.le]
    · rw [hφ _ _ h, max_eq_right hkj.le, min_eq_left hkj.le]

/-- **Off the circle** the generators are one by convention, and the relations only say that the
members of a row commute with their conjugates and that earlier members normalise the row. -/
theorem hasRelations_iff_of_not_onCircle (hp : ¬ OnCircle p) {Q : Type*} [Group Q]
    {f : Fin n → Fin n → Q} : HasRelations p f ↔
      (∀ m i, i < m → ∀ g ∈ Subgroup.closure (f m '' Iio m), Commute (f m i) (g * f m i * g⁻¹)) ∧
        ∀ j k m l, k < j → j < m → l < m →
          f j k * f m l * (f j k)⁻¹ ∈ Subgroup.closure (f m '' Iio m) := by
  have hgen : ∀ j k, gen p j k = 1 := fun j k => dif_neg fun h => hp h.1
  have himage : ∀ m, f m '' Iio m = FreeGroup.lift (f m) '' (FreeGroup.of '' Iio m) := fun m => by
    simp [image_image]
  refine ⟨fun h => ⟨h.commute, fun j k m l hk hj hl => ?_⟩,
    fun h => ⟨h.1, fun j k m l hk hj hl => ?_⟩⟩
  · obtain ⟨w, hw, -, e⟩ := h.conj j k m l hk hj hl
    rw [e, himage, ← MonoidHom.map_closure]
    exact ⟨w, hw, rfl⟩
  · have h2 := h.2 j k m l hk hj hl
    rw [himage, ← MonoidHom.map_closure] at h2
    obtain ⟨w, hw, e⟩ := h2
    have h1 : FreeGroup.lift (gen p m) = 1 := FreeGroup.ext_hom _ _ fun i => by simp [hgen]
    exact ⟨w, hw, by simp [hgen, h1], e.symm⟩

/-- Off the circle the relations are weaker than those of the group of string links. -/
theorem exists_hasRelations_not_stringLinkRelations :
    ∃ (p : Fin 3 ↪ openDisc) (f : Fin 3 → Fin 3 → Equiv.Perm (Fin 3)),
      HasRelations p f ∧ ¬ Published.LinkHomotopy.StringLinkRelations fun i j => f j i := by
  let p : Fin 3 ↪ openDisc :=
    { toFun := fun i => ⟨(i : ℕ) / 4, mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat, div_lt_one (by norm_num)]
        exact_mod_cast i.2.trans (by norm_num))⟩
      inj' := fun i j e => Fin.ext <| by
        have h : ((i : ℕ) : ℂ) / 4 = (j : ℕ) / 4 := congrArg Subtype.val e
        exact_mod_cast (div_left_inj' (by norm_num)).1 h }
  let x : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1, finRotate 3]
  have hp : ¬ OnCircle p := fun h => by
    have h0 : ‖(((0 : Fin 3) : ℕ) : ℂ) / 4‖ = 1 / 2 := h 0
    norm_num at h0
  refine ⟨p, fun j _ => x j, (hasRelations_iff_of_not_onCircle hp).2
    ⟨fun m i _ g hg => ?_, fun j k m l hk hj hl => ?_⟩, fun h => ?_⟩
  · have hg' : g ∈ Subgroup.closure {x m} := Subgroup.closure_mono (by simp) hg
    obtain ⟨t, rfl⟩ := Subgroup.mem_closure_singleton.1 hg'
    rw [((Commute.refl (x m)).zpow_left t).eq, mul_inv_cancel_right]
    exact Commute.refl _
  · have h3 : ∀ j k m : Fin 3, k < j → j < m → j = 1 ∧ m = 2 := by decide
    obtain ⟨rfl, rfl⟩ := h3 j k m hk hj
    rw [show x 1 * x 2 * (x 1)⁻¹ = (x 2)⁻¹ by decide]
    exact inv_mem (Subgroup.subset_closure ⟨0, by decide, rfl⟩)
  · have h1 := h.of_eq_right (r := 0) (s := 1) (j := 2) (by decide) (by decide)
    revert h1
    decide

end Published.Links.LinkHomotopyRelations

end
