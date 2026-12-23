/-
Squeezing a configuration into a band, and putting one more strand beside it.
-/
import Canon.Lemmas.LinkHomotopy.ClassGroup
import Canon.Lemmas.LinkHomotopy.Insertion.Uniqueness
import Canon.Lemmas.LinkHomotopy.Relation.Algebra

/-!
# Squeezed configurations

A configuration is link-homotopic to the one squeezed into the heights between one half and three
quarters, with vertical lines below and above.  The cylinder then has much room off the strands:
the levels outside the band away from the points, the images of the points off the strands, and,
if the strands stay in the open disc, the wall over the circle.  A further strand is put into
this room, and moved there.

## Main definitions and results

* `LinkHomotopy.Config.squeeze`, `LinkHomotopy.Config.squeeze_path`.
* `LinkHomotopy.Config.free`, `LinkHomotopy.Config.band_mem_free_squeeze`.
* `LinkHomotopy.Config.insertFree`, `LinkHomotopy.Config.insertClass`: one more strand.
* `LinkHomotopy.Config.mk_eq_insertClass`, `LinkHomotopy.Config.insertClass_congr`,
  `LinkHomotopy.Config.insertClass_family`: its laws.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder)

noncomputable section

namespace LinkHomotopy

namespace Config

variable {n : ℕ}

/-- The affine map of the heights onto the middle quarter of the upper half. -/
def band : C(ℂ × ℝ, ℂ × ℝ) := upper.comp lower

/-- The value of the map into the band. -/
theorem band_apply (x : ℂ × ℝ) : band x = (x.1, 1 / 2 + x.2 / 4) := by
  refine Prod.ext rfl ?_
  show 1 / 2 + x.2 / 2 / 2 = _
  ring

/-- The points of the cylinder off all strands. -/
def free {p : Fin n → ℂ} (D : Config p) : Set (ℂ × ℝ) :=
  {x ∈ cylinder | ∀ j t, D.path j t ≠ x}

/-- A path squeezed into the band, between vertical segments. -/
def squeezePath {z : ℂ} (γ : Path ((z, 0) : ℂ × ℝ) (z, 1)) : Path ((z, 0) : ℂ × ℝ) (z, 1) :=
  (Path.segment ((z, 0) : ℂ × ℝ) (z, 1 / 2)).trans
    (((γ.map band.continuous).cast (by simp [band_apply]) (by simp [band_apply]; norm_num)).trans
      (Path.segment ((z, 3 / 4) : ℂ × ℝ) (z, 1)))

/-- The points of a squeezed path. -/
theorem squeezePath_cases {z : ℂ} (γ : Path ((z, 0) : ℂ × ℝ) (z, 1)) (t : I) :
    ((squeezePath γ t).1 = z ∧ (squeezePath γ t).2 ∈ Icc (0 : ℝ) 1 \ Ioo (1 / 2) (3 / 4)) ∨
      ∃ s, squeezePath γ t = band (γ s) := by
  have hv : ∀ {a b : ℝ}, a ≤ b → ∀ s, Path.segment ((z, a) : ℂ × ℝ) (z, b) s ∈
      ({z} : Set ℂ) ×ˢ Icc a b := fun hab =>
    Path.segment_mem_of_convex ((convex_singleton z).prod (convex_Icc _ _)) ⟨rfl, le_rfl, hab⟩
      ⟨rfl, hab, le_rfl⟩
  rw [squeezePath, Path.trans_apply]
  split_ifs
  · obtain ⟨h1, h2, h3⟩ := hv (show (0 : ℝ) ≤ 1 / 2 by norm_num) _
    exact Or.inl ⟨h1, ⟨h2, by linarith⟩, fun h => by linarith [h.1]⟩
  rw [Path.trans_apply]
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hv (show (3 / 4 : ℝ) ≤ 1 by norm_num) _
    exact Or.inl ⟨h1, ⟨by linarith, h3⟩, fun h => by linarith [h.2]⟩

/-- The heights of a squeezed path are those of the open interval, except at the ends. -/
theorem squeezePath_height {z : ℂ} {γ : Path ((z, 0) : ℂ × ℝ) (z, 1)}
    (hγ : ∀ s, (γ s).2 ∈ Icc (0 : ℝ) 1) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (squeezePath γ t).2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨t0, t1⟩ := coe_mem_Ioo h0 h1
  rw [squeezePath, Path.trans_apply]
  split_ifs with h
  · simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul]
    constructor <;> nlinarith
  rw [Path.trans_apply]
  split_ifs with h'
  · simp only [Path.cast_coe, Path.map_coe, comp_apply, band_apply]
    set u := γ _ with hu
    have hu' : u.2 ∈ Icc (0 : ℝ) 1 := hu ▸ hγ _
    exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  · simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul]
    constructor <;> nlinarith

/-- Squeezing respects continuous families of paths. -/
theorem squeezePath_continuous {z : ℂ} (R : I → Path ((z, 0) : ℂ × ℝ) (z, 1))
    (hR : Continuous fun w : I × I => R w.1 w.2) :
    Continuous fun w : I × I => squeezePath (R w.1) w.2 := by
  obtain ⟨g, hg⟩ : ∃ g : C(ℂ × ℝ, ℂ × ℝ), g = band := ⟨_, rfl⟩
  have h0 : g (z, 0) = (z, 1 / 2) := by simp [hg, band_apply]
  have h1 : g (z, 1) = (z, 3 / 4) := by simp [hg, band_apply]; norm_num
  let M : I → Path ((z, 1 / 2) : ℂ × ℝ) (z, 3 / 4) := fun u =>
    ((R u).map g.continuous).cast h0.symm h1.symm
  have e : ∀ u, squeezePath (R u) = (Path.segment ((z, 0) : ℂ × ℝ) (z, 1 / 2)).trans
      ((M u).trans (Path.segment ((z, 3 / 4) : ℂ × ℝ) (z, 1))) := by
    subst hg
    exact fun u => rfl
  simp only [e]
  have hM : Continuous fun w : I × I => M w.1 w.2 := g.continuous.comp hR
  have hs : ∀ x y : ℂ × ℝ, Continuous fun w : I × I => Path.segment x y w.2 := fun x y =>
    (Path.segment x y).continuous.comp continuous_snd
  exact Path.trans_continuous_family (a := fun _ : I => ((z, 0) : ℂ × ℝ))
    (b := fun _ => ((z, 1 / 2) : ℂ × ℝ)) (c := fun _ => ((z, 1) : ℂ × ℝ))
    (fun _ => Path.segment ((z, 0) : ℂ × ℝ) (z, 1 / 2)) (hs _ _)
    (fun u => (M u).trans (Path.segment ((z, 3 / 4) : ℂ × ℝ) (z, 1)))
    (Path.trans_continuous_family (a := fun _ : I => ((z, 1 / 2) : ℂ × ℝ))
      (b := fun _ => ((z, 3 / 4) : ℂ × ℝ)) (c := fun _ => ((z, 1) : ℂ × ℝ)) M hM
      (fun _ => Path.segment ((z, 3 / 4) : ℂ × ℝ) (z, 1)) (hs _ _))

variable {p : Fin n ↪ openDisc}

/-- The configuration squeezed into the band. -/
def squeeze (D : Config (centres p)) : Config (centres p) :=
  (straightConfig p).stack (D.stack (straightConfig p))

/-- Squeezing does not change the class. -/
theorem mk_squeeze (D : Config (centres p)) :
    ConfigClass.mk D.squeeze = ConfigClass.mk D := by
  simp only [squeeze, ← ConfigClass.mk_mul_mk, ← ConfigClass.one_def, one_mul, mul_one]

/-- The strands of a squeezed configuration. -/
theorem squeeze_path (D : Config (centres p)) (j : Fin n) :
    D.squeeze.path j = squeezePath (D.path j) := by
  ext1; funext t
  show Config.stackPath _ _ j t = _
  rw [Config.stackPath_apply, squeezePath, Path.trans_apply]
  split_ifs with h
  · simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    refine Prod.ext ?_ ?_ <;> simp [straightConfig, Config.straight, Config.lower]
    all_goals ring
  · show Config.upper (Config.stackPath _ _ j _) = _
    rw [Config.stackPath_apply, Path.trans_apply]
    split_ifs
    · rfl
    · simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
      refine Prod.ext ?_ ?_ <;> simp [straightConfig, Config.straight, Config.upper]
      all_goals ring

/-- Outside the open band, a point over none of the points is off the squeezed strands. -/
theorem mem_free_squeeze {D : Config (centres p)} {x : ℂ × ℝ} (hx : x ∈ cylinder)
    (hh : x.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4)) (hp : ∀ j, x.1 ≠ centres p j) :
    x ∈ D.squeeze.free := by
  refine ⟨hx, fun j t e => ?_⟩
  rw [squeeze_path] at e
  rcases squeezePath_cases (D.path j) t with ⟨h1, -⟩ | ⟨s, hs⟩
  · exact hp j (e ▸ h1)
  · rw [hs, band_apply] at e
    obtain rfl : x = ((D.path j s).1, 1 / 2 + (D.path j s).2 / 4) := e.symm
    rcases eq_or_ne s 0 with rfl | h0
    · exact hp j (by simp)
    rcases eq_or_ne s 1 with rfl | h1
    · exact hp j (by simp)
    obtain ⟨a, b⟩ := D.height_mem j s h0 h1
    exact hh ⟨by linarith, by linarith⟩

/-- The image in the band of a point off the strands is off the squeezed strands. -/
theorem band_mem_free_squeeze {D : Config (centres p)} {x : ℂ × ℝ} (hx : x ∈ D.free) :
    band x ∈ D.squeeze.free := by
  obtain ⟨⟨hm, h0, h1⟩, hne⟩ := hx
  refine ⟨⟨by simpa [band_apply] using hm, by simp only [band_apply]; linarith,
    by simp only [band_apply]; linarith⟩, fun j t e => ?_⟩
  rw [squeeze_path] at e
  rcases squeezePath_cases (D.path j) t with ⟨hz, -, hh⟩ | ⟨s, hs⟩
  · rw [e, band_apply] at hz hh
    rcases eq_or_lt_of_le h0 with h | h
    · exact hne j 0 (by rw [Path.source]; exact Prod.ext hz.symm h)
    rcases eq_or_lt_of_le h1 with h' | h'
    · exact hne j 1 (by rw [Path.target]; exact Prod.ext hz.symm h'.symm)
    exact hh ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  · rw [hs, band_apply, band_apply, Prod.mk.injEq] at e
    exact hne j s (Prod.ext e.1 (by linarith [e.2]))

/-- A point over the circle is off strands that stay in the open disc. -/
theorem mem_free_of_norm {q : Fin n → ℂ} {D : Config q} (hD : ∀ j t, ‖(D.path j t).1‖ < 1)
    {x : ℂ × ℝ} (hx : x ∈ cylinder) (h1 : ‖x.1‖ = 1) : x ∈ D.free :=
  ⟨hx, fun j t e => (hD j t).ne (e ▸ h1)⟩

/-- A point over a set that the strands avoid is off the strands. -/
theorem mem_free_of_notMem {q : Fin n → ℂ} {D : Config q} {W : Set ℂ}
    (hD : ∀ j t, (D.path j t).1 ∉ W) {x : ℂ × ℝ} (hx : x ∈ cylinder) (hW : x.1 ∈ W) :
    x ∈ D.free :=
  ⟨hx, fun j t e => hD j t (e ▸ hW)⟩

/-- Paths homotopic off the strands are still so after squeezing. -/
theorem squeezePath_homotopicIn {D : Config (centres p)} {z : ℂ} (hz : ∀ j, z ≠ centres p j)
    {γ γ' : Path ((z, 0) : ℂ × ℝ) (z, 1)} (h : γ.HomotopicIn D.free γ') :
    (squeezePath γ).HomotopicIn D.squeeze.free (squeezePath γ') := by
  have hm : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using (h.mem_left 0).1.1
  have hv : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc (0 : ℝ) 1 \ Ioo (1 / 2) (3 / 4) → ∀ s,
      Path.segment ((z, a) : ℂ × ℝ) (z, b) s ∈ D.squeeze.free := fun a b hab hsub s => by
    obtain ⟨h1, h2⟩ := Path.segment_mem_of_convex ((convex_singleton z).prod (convex_Icc a b))
      (show ((z, a) : ℂ × ℝ) ∈ _ from ⟨rfl, le_rfl, hab⟩)
      (show ((z, b) : ℂ × ℝ) ∈ _ from ⟨rfl, hab, le_rfl⟩) s
    rw [mem_singleton_iff] at h1
    refine mem_free_squeeze ⟨?_, (hsub h2).1⟩ (hsub h2).2 fun j => ?_
    · rw [h1]; exact hm
    · rw [h1]; exact hz j
  have h0 := hv 0 (1 / 2) (by norm_num) fun x hx =>
    ⟨⟨hx.1, by linarith [hx.2]⟩, fun h => by linarith [h.1, hx.2]⟩
  have h1 := hv (3 / 4) 1 (by norm_num) fun x hx =>
    ⟨⟨by linarith [hx.1], hx.2⟩, fun h => by linarith [h.2, hx.1]⟩
  exact (Path.HomotopicIn.refl h0).hcomp
    (((h.map band.continuous fun x hx => band_mem_free_squeeze hx).cast _ _).hcomp
      (Path.HomotopicIn.refl h1))

/-! ### One more strand -/

variable {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)}
  {D D' : Config (centres (i.succAboveEmb.trans p))}
  {R R' : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1)}

/-- The configuration with one more strand off the others. -/
def insertFree (R : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1))
    (D : Config (centres (i.succAboveEmb.trans p))) (hR : ∀ t, R t ∈ D.free)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1) : Config (centres p) :=
  insertStrand R D (fun t => (hR t).1) hh fun j s t e => (hR s).2 j t e.symm

/-- The inserted strand. -/
theorem insertFree_path_self (hR : ∀ t, R t ∈ D.free)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1) :
    (insertFree R D hR hh).path i = R := by
  simp [insertFree, insertStrand]

/-- The other strands. -/
theorem insertFree_path (hR : ∀ t, R t ∈ D.free)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1) (j : Fin n) :
    (insertFree R D hR hh).path (i.succAbove j) = D.path j := by
  simp [insertFree, insertStrand]

/-- Deleting the inserted strand. -/
theorem insertFree_restrict (hR : ∀ t, R t ∈ D.free)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1) :
    (insertFree R D hR hh).restrict i.succAbove Fin.succAbove_right_injective = D :=
  Config.ext fun j t => congrArg (· t) (insertFree_path hR hh j)

/-- A configuration is one with one more strand. -/
theorem eq_insertFree {c : Config (centres p)} (hR : ∀ t, R t ∈ D.free)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1) (hi : ∀ t, c.path i t = R t)
    (hj : ∀ j t, c.path (i.succAbove j) t = D.path j t) : c = insertFree R D hR hh :=
  Config.ext <| Fin.forall_iff_succAbove i |>.2
    ⟨fun t => by rw [insertFree_path_self]; exact hi t,
      fun j t => by rw [insertFree_path]; exact hj j t⟩

/-- The points off the others are those off the strands of the smaller configuration. -/
theorem free_subset {c : Config (centres p)}
    (hj : ∀ j t, c.path (i.succAbove j) t = D.path j t) :
    D.free ⊆ cylinder \ c.others i := fun x hx => ⟨hx.1, fun h => by
  obtain ⟨k, hk, t, e⟩ := mem_others.1 h
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
  exact hx.2 j t ((hj j t).symm.trans e)⟩

/-- Moving the inserted strand off the others is a link homotopy. -/
theorem homotopic_insertFree (h : R.HomotopicIn D.free R')
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1)
    (hh' : ∀ t, t ≠ 0 → t ≠ 1 → (R' t).2 ∈ Ioo (0 : ℝ) 1) :
    (insertFree R D h.mem_left hh).Homotopic (insertFree R' D h.mem_right hh') := by
  refine homotopic_update (i := i) ?_ fun k hk => ?_
  · rw [insertFree_path_self, insertFree_path_self]
    exact h.mono (free_subset fun j t => by rw [insertFree_path]; rfl)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [insertFree_path, insertFree_path]

/-- A continuous family of inserted strands is a link homotopy. -/
theorem homotopic_insertFree_family (D : I → Config (centres (i.succAboveEmb.trans p)))
    (R : I → Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1))
    (hD : ∀ j, Continuous fun z : I × I => (D z.1).path j z.2)
    (hRc : Continuous fun z : I × I => R z.1 z.2) (hR : ∀ u t, R u t ∈ (D u).free)
    (hh : ∀ u t, t ≠ 0 → t ≠ 1 → (R u t).2 ∈ Ioo (0 : ℝ) 1) :
    (insertFree (R 0) (D 0) (hR 0) (hh 0)).Homotopic
      (insertFree (R 1) (D 1) (hR 1) (hh 1)) :=
  homotopic_of_family (fun u => insertFree (R u) (D u) (hR u) (hh u)) <|
    Fin.forall_iff_succAbove i |>.2
      ⟨by simp only [insertFree_path_self]; exact hRc,
        fun j => by simp only [insertFree_path]; exact hD j⟩

/-- A squeezed configuration with one more strand. -/
theorem squeeze_insertFree (hR : ∀ t, R t ∈ D.free)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1)
    (hR' : ∀ t, squeezePath R t ∈ D.squeeze.free)
    (hh' : ∀ t, t ≠ 0 → t ≠ 1 → (squeezePath R t).2 ∈ Ioo (0 : ℝ) 1) :
    (insertFree R D hR hh).squeeze = insertFree (squeezePath R) D.squeeze hR' hh' :=
  eq_insertFree hR' hh' (fun t => by rw [squeeze_path, insertFree_path_self])
    fun j t => by rw [squeeze_path, squeeze_path, insertFree_path]; rfl

/-- The other points are not the point of the inserted strand. -/
theorem centres_ne_succAbove (j : Fin n) :
    centres p i ≠ centres (i.succAboveEmb.trans p) j :=
  fun e => Fin.succAbove_ne i j (centres_injective p e).symm

/-- The class of the configuration with one more strand, squeezed with the others. -/
def insertClass (R : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1))
    (D : Config (centres (i.succAboveEmb.trans p))) (hR : ∀ t, R t ∈ D.free) : ConfigClass p :=
  ConfigClass.mk (insertFree (squeezePath R) D.squeeze
    (squeezePath_homotopicIn centres_ne_succAbove (Path.HomotopicIn.refl hR)).mem_left
    (squeezePath_height fun s => (hR s).1.2))

/-- The class depends on the inserted strand only up to homotopy off the others. -/
theorem insertClass_congr (h : R.HomotopicIn D.free R') :
    insertClass R D h.mem_left = insertClass R' D h.mem_right :=
  ConfigClass.mk_eq_mk_iff.2 (homotopic_insertFree
    (squeezePath_homotopicIn centres_ne_succAbove h)
    (squeezePath_height fun s => (h.mem_left s).1.2)
    (squeezePath_height fun s => (h.mem_right s).1.2))

/-- The class of a configuration is that of one strand inserted in the others. -/
theorem mk_eq_insertClass (c : Config (centres p)) (hi : ∀ t, c.path i t = R t)
    (hj : ∀ j t, c.path (i.succAbove j) t = D.path j t) (hR : ∀ t, R t ∈ D.free) :
    ConfigClass.mk c = insertClass R D hR := by
  have hh : ∀ t, t ≠ 0 → t ≠ 1 → (R t).2 ∈ Ioo (0 : ℝ) 1 :=
    fun t a b => hi t ▸ c.height_mem i t a b
  rw [eq_insertFree hR hh hi hj, ← mk_squeeze, squeeze_insertFree hR hh
    (squeezePath_homotopicIn centres_ne_succAbove (Path.HomotopicIn.refl hR)).mem_left
    (squeezePath_height fun s => (hR s).1.2)]
  rfl

/-- Continuous families of inserted strands give one class. -/
theorem insertClass_family (D : I → Config (centres (i.succAboveEmb.trans p)))
    (R : I → Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1))
    (hD : ∀ j, Continuous fun z : I × I => (D z.1).path j z.2)
    (hRc : Continuous fun z : I × I => R z.1 z.2) (hR : ∀ u t, R u t ∈ (D u).free) :
    insertClass (R 0) (D 0) (hR 0) = insertClass (R 1) (D 1) (hR 1) := by
  refine ConfigClass.mk_eq_mk_iff.2 (homotopic_insertFree_family (fun u => (D u).squeeze)
    (fun u => squeezePath (R u)) (fun j => ?_) (squeezePath_continuous R hRc)
    (fun u => (squeezePath_homotopicIn centres_ne_succAbove
      (Path.HomotopicIn.refl (hR u))).mem_left)
    fun u => squeezePath_height fun s => (hR u s).1.2)
  simp only [squeeze_path]
  exact squeezePath_continuous (fun u => (D u).path j) (hD j)

end Config

end LinkHomotopy

end
