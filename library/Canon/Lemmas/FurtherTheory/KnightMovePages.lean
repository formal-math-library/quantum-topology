/-
The pages of the Lee spectral sequence of the example for which, as we read it, the statement does not hold in the Knight Move Conjecture.
-/
import Canon.Lemmas.FurtherTheory.LeeScanContraction
import Canon.Lemmas.Khovanov.LeePageHomology
import Canon.Lemmas.Knot.KnightMoveScan.Homology

/-!
# The Lee spectral sequence of the diagram with 38 crossings

The last stage of the scan of the diagram has a generator for each of the 264 dimensions of
Khovanov homology.  Its part that raises the degree by `4` is contracted away from four
generators, so the second page has four lines.  The second differential joins two of them and the
other two stay.

* `FurtherTheory.KnightMove.finrank_leePage_two`: the second page.
* `FurtherTheory.KnightMove.bijective_leePageDifferential_two`: the second differential.
* `FurtherTheory.KnightMove.leePage_of_three_le`: the later pages.
-/

noncomputable section

namespace FurtherTheory

open KhovanovB KhovanovB.ColourScan Knot Finset Diagram

/-- A nonzero map between lines is bijective. -/
theorem bijective_of_ne_zero_of_finrank_eq_one {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (hV : Module.finrank ℚ V = 1) (hW : Module.finrank ℚ W = 1)
    {f : V →ₗ[ℚ] W} (hf : f ≠ 0) : Function.Bijective f := by
  have : FiniteDimensional ℚ V := Module.finite_of_finrank_eq_succ hV
  have : FiniteDimensional ℚ W := Module.finite_of_finrank_eq_succ hW
  have hr : Module.finrank ℚ (LinearMap.range f) ≠ 0 := fun h0 =>
    hf (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0))
  have htop : LinearMap.range f = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have := Submodule.finrank_le (LinearMap.range f)
    omega
  have hsurj := LinearMap.range_eq_top.1 htop
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hW.symm)).2 hsurj,
    hsurj⟩

/-- A zero space of a page stays zero on the next page. -/
theorem subsingleton_leePage_succ {D : PD} (o : D.Orientation) {k : ℕ} {i j : ℤ}
    (h : Subsingleton (leePage D o k i j)) : Subsingleton (leePage D o (k + 1) i j) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 4 * (k : ℤ) := ⟨j - 4 * k, by ring⟩
  obtain ⟨e⟩ := nonempty_homology_leePageDifferential_equiv o k i j
  exact e.symm.injective.subsingleton

/-- The source of an injective differential is zero on the next page. -/
theorem subsingleton_leePage_succ_of_injective {D : PD} (o : D.Orientation) {k : ℕ} {i j : ℤ}
    (h : Function.Injective (leePageDifferential D o k i j)) :
    Subsingleton (leePage D o (k + 1) i j) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 4 * (k : ℤ) := ⟨j - 4 * k, by ring⟩
  obtain ⟨e⟩ := nonempty_homology_leePageDifferential_equiv o k i j
  have : Subsingleton ↥(LinearMap.ker (leePageDifferential D o k (i + 1) (j + 4 * k))) := by
    rw [LinearMap.ker_eq_bot.2 h]
    infer_instance
  have := (Submodule.mkQ_surjective ((LinearMap.range (leePageDifferential D o k i j)).submoduleOf
    (LinearMap.ker (leePageDifferential D o k (i + 1) (j + 4 * k))))).subsingleton
  exact e.symm.injective.subsingleton

/-- The target of a surjective differential is zero on the next page. -/
theorem subsingleton_leePage_succ_of_surjective {D : PD} (o : D.Orientation) {k : ℕ} {i j : ℤ}
    (h : Function.Surjective (leePageDifferential D o k i j)) :
    Subsingleton (leePage D o (k + 1) (i + 1) (j + 4 * k)) := by
  obtain ⟨e⟩ := nonempty_homology_leePageDifferential_equiv o k i j
  have : Subsingleton (↥(LinearMap.ker (leePageDifferential D o k (i + 1) (j + 4 * k))) ⧸
      (LinearMap.range (leePageDifferential D o k i j)).submoduleOf _) := by
    rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top,
      LinearMap.range_eq_top.2 h]
    exact le_top
  exact e.symm.injective.subsingleton

/-- A space whose two differentials are zero is unchanged on the next page. -/
theorem finrank_leePage_succ {D : PD} (o : D.Orientation) {k : ℕ} {i j : ℤ}
    (hin : Subsingleton (leePage D o k (i - 1) (j - 4 * k)))
    (hout : Subsingleton (leePage D o k (i + 1) (j + 4 * k))) :
    Module.finrank ℚ (leePage D o (k + 1) i j) = Module.finrank ℚ (leePage D o k i j) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 4 * (k : ℤ) := ⟨j - 4 * k, by ring⟩
  rw [add_sub_cancel_right, add_sub_cancel_right] at hin
  obtain ⟨e⟩ := nonempty_homology_leePageDifferential_equiv o k i j
  have hk : LinearMap.ker (leePageDifferential D o k (i + 1) (j + 4 * k)) = ⊤ :=
    LinearMap.ker_eq_top.2 (LinearMap.ext fun x => hout.elim _ _)
  have hr : LinearMap.range (leePageDifferential D o k i j) = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by rw [hin.elim x 0, map_zero]; rfl)
  rw [← e.finrank_eq]
  refine ((Submodule.quotEquivOfEqBot _ ?_).trans
    (LinearEquiv.ofTop _ hk)).finrank_eq
  rw [hr, Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype]

namespace KnightMove



/-- Rows of the last stage from number 0. -/
def rows1 : List Row := [
  (0, -9, [(5, 6)]), (1, -7, [(3, -6)]), (2, -5, [(14, 6)]), (2, -3, []), (1, -7, [(6, 6)]),
  (1, -5, []), (2, -3, []), (3, -3, [(8, -6), (16, 12)]), (4, 1, []), (4, -1, [(11, 6), (62, 3)]),
  (3, -3, [(16, 6), (60, 12)]), (5, 3, []), (2, -5, [(13, 6)]), (3, -1, []), (3, -1, []),
  (5, 1, [(64, -6)]), (4, 1, []), (4, -3, [(159, -3)]), (6, 3, [(210, 24)]),
  (8, 1, [(21, 6), (104, 6), (177, 6)]), (9, 3, [(23, 12), (178, -12), (179, -12)]),
  (9, 5, [(107, -48), (169, 24)]),
  (9, 3, [(23, -12), (83, 24), (155, -16), (155, -128), (178, 12), (179, 60)]),
  (10, 7, [(114, -12), (180, 24), (237, 24)]), (10, 5, [(152, -24)]),
  (10, 5, [(152, -32), (152, -64), (232, -48)]),
  (10, 3, [(114, 32), (114, 640), (180, -32), (180, -640), (233, -48), (237, -192)]),
  (6, -1, [(29, 6)]), (7, 1, [(208, 6)]), (7, 3, []), (16, 19, []), (16, 17, [(124, -36)]),
  (15, 13, [(31, 8), (48, 12), (122, -24), (141, 24), (206, -2)])]

/-- Rows of the last stage from number 33. -/
def rows2 : List Row := [
  (17, 17, [(134, 56), (134, 1024), (137, 24), (247, -8), (247, -64)]),
  (19, 21, [(55, 48), (55, 192)]), (6, 3, [(210, -24)]), (7, 5, [(212, -12)]),
  (17, 17, [(38, -12), (134, -576)]), (18, 21, [(126, -576)]),
  (18, 19, [(54, 8), (54, 64), (135, 12), (139, -42)]), (17, 17, []), (17, 15, []),
  (18, 19, [(139, -6)]), (17, 21, []), (18, 23, []), (15, 15, [(123, 12)]), (16, 19, []),
  (15, 13, [(48, -2)]), (16, 17, []), (16, 15, [(50, 24)]), (17, 19, []), (14, 15, []),
  (16, 17, [(43, -12), (101, -36), (124, 36), (220, -12)]), (15, 13, [(31, -4), (122, 12)]),
  (19, 23, []), (20, 25, []), (4, -1, [(11, 6)]), (5, 3, []), (6, 3, [(67, 12), (210, 12)]),
  (3, -3, [(60, 6)]), (4, 1, []), (4, -1, [(57, -6)]), (5, 3, []), (5, 1, [(64, -12), (66, -24)]),
  (6, 5, []), (6, 3, [(210, -24)])]

/-- Rows of the last stage from number 66. -/
def rows3 : List Row := [
  (6, 5, []), (7, 7, []), (12, 9, [(70, 24), (70, 576), (78, 2), (78, 64), (181, 3), (200, -36),
  (200, -384), (240, -12)]), (12, 7, [(71, 24), (174, -24), (182, 3), (190, -3)]), (13, 13, []),
  (13, 11, [(72, -6), (238, 6)]), (14, 15, [(239, 12)]), (13, 13, []), (14, 13, [(79, -24),
  (80, -12), (80, -192), (154, 16), (154, 128), (175, 24), (189, -12), (219, 24), (219, 192),
  (226, -12), (251, -24)]), (12, 9, [(70, -48), (78, -6), (200, 36), (240, -12)]),
  (13, 11, [(72, 24), (77, -3), (238, -42)]), (14, 15, [(239, -8), (239, -64)]), (13, 13, []),
  (15, 17, []), (15, 17, []), (17, 19, [(44, 12), (125, -8), (125, -64)]), (17, 21, []),
  (10, 7, [(114, -48), (180, 48), (237, -48)]),
  (10, 5, [(85, 6), (115, -32), (115, -64), (232, -24)]), (11, 9, [(117, 192)]),
  (12, 9, [(70, 18), (73, 6), (78, -12), (99, 6), (200, 12), (240, -32), (240, -64)]),
  (14, 15, [(239, 576)]), (14, 15, []), (14, 13, [(80, -12)]), (16, 19, []),
  (11, 7, [(92, -12), (94, -6), (196, 24)]), (12, 11, [(197, 12)]), (11, 7, [(94, -6)]),
  (12, 11, []), (12, 9, [(70, 60), (200, -48)]), (11, 7, [(98, 12), (217, 24)]),
  (12, 9, [(70, -38), (70, -64), (78, -12), (99, 6), (200, 60), (240, -24)]), (12, 11, [])]

/-- Rows of the last stage from number 99. -/
def rows4 : List Row := [
  (13, 13, []), (14, 13, [(79, -12), (219, 36), (251, -12)]), (17, 21, []), (17, 19, [(133, 24)]),
  (15, 17, []), (9, 5, [(107, 8), (107, 64), (169, -24)]), (11, 11, []),
  (11, 9, [(117, 8), (117, 64), (231, -24)]), (10, 9, []), (12, 11, [(132, -6)]),
  (13, 11, [(51, 12), (72, 32), (72, 64), (77, -12), (88, 24), (110, -6), (222, 36), (227, -6),
  (238, -32), (238, -448)]), (14, 15, [(239, -48), (239, -576)]), (11, 7, [(112, 12)]),
  (12, 11, []), (12, 9, [(70, 12), (200, -12), (240, 12)]), (11, 11, []), (11, 9, [(117, 12)]),
  (13, 13, [(118, 6), (195, -6)]), (12, 13, []), (14, 17, []),
  (15, 15, [(46, -48), (90, -12), (176, 12), (218, -8), (218, -64)]), (14, 13, [(219, 12)]),
  (15, 15, [(46, -12)]), (16, 17, [(124, -12)]), (16, 19, []), (17, 21, []), (18, 23, []),
  (19, 25, []), (20, 23, []), (16, 15, [(136, 32), (136, 256)]),
  (18, 19, [(54, 8), (54, 64), (139, -48), (259, -24)]), (16, 13, [(40, 24)]),
  (16, 11, [(41, -8), (136, -192)])]

/-- Rows of the last stage from number 132. -/
def rows5 : List Row := [
  (13, 15, []), (18, 23, []), (18, 21, [(126, 12)]), (19, 23, []), (17, 19, []),
  (18, 21, [(126, -44), (126, -640)]), (18, 19, [(54, -36), (139, 6)]), (19, 23, []),
  (20, 23, [(252, 24)]), (16, 17, []), (20, 25, []), (22, 29, []), (5, -1, [(35, 6), (65, -6)]),
  (6, 1, [(36, 6), (211, -6)]), (9, 9, []), (8, 5, [(146, -12), (192, 12)]), (8, 5, []),
  (10, 7, [(151, 12)]), (9, 5, [(221, -12)]), (11, 11, []), (11, 9, []),
  (15, 15, [(46, -36), (90, 24), (176, -12), (218, 8), (218, 64)]), (15, 17, []),
  (10, 7, [(114, -12), (180, 12)]), (11, 9, [(117, -24), (157, -12)]), (12, 13, []),
  (14, 13, [(103, -12), (175, -12)]), (5, 1, []), (5, -1, [(18, -12), (35, -12)]),
  (7, 3, [(162, 12)]), (8, 7, []), (8, 5, [(146, -12)]), (9, 5, [(168, 12)])]

/-- Rows of the last stage from number 165. -/
def rows6 : List Row := [
  (10, 7, [(105, 12)]), (8, 3, [(167, 6)]), (9, 7, []), (10, 9, []), (10, 9, []),
  (12, 11, [(132, -6), (234, -12)]), (13, 11, [(72, 192), (222, -12), (238, -192)]),
  (13, 9, [(120, 48), (223, 12), (243, -12), (248, 6)]), (12, 9, [(70, 12), (200, -12)]),
  (13, 11, [(51, -12), (72, -20), (72, -64), (222, 12), (238, 20), (238, 64)]), (15, 17, []),
  (16, 19, []), (9, 5, [(107, -24)]), (10, 7, [(180, 12)]),
  (10, 7, [(114, -12), (180, 12), (237, 24)]), (11, 11, []), (13, 13, []), (13, 11, [(51, -36),
  (72, -16), (72, -128), (88, 12), (222, 24), (227, -6), (238, 16), (238, 128)]),
  (15, 15, [(30, 4), (46, -8), (46, -64), (90, 12), (123, 40), (123, 320), (218, -24)]),
  (11, 7, [(112, 36), (185, -6), (196, -56), (196, -64)]), (12, 11, [(197, -56), (197, -64)]),
  (13, 11, [(51, -56), (51, -64), (72, -32), (72, -1024), (77, -36), (87, 12), (88, 24), (110, 6),
  (222, 16), (222, 128), (227, -12), (238, 576)]), (11, 7, [(188, -6)]), (12, 11, []),
  (15, 17, []), (13, 11, [(51, 60), (72, 32), (72, 448), (88, 12), (222, -8), (222, -64),
  (227, -6), (238, -32), (238, -448)]), (7, 1, [(148, 3)]), (9, 9, []), (10, 11, []), (9, 7, []),
  (14, 17, []), (12, 11, [(197, 6)]), (13, 15, [])]

/-- Rows of the last stage from number 198. -/
def rows7 : List Row := [
  (13, 13, [(195, -6)]), (14, 13, [(103, 12)]), (13, 13, []), (15, 15, [(218, -12)]),
  (15, 13, [(31, 8), (122, 192), (141, -24), (203, -4)]), (16, 17, [(124, -8), (124, -640)]),
  (16, 15, [(50, -16), (50, -128), (102, -16), (102, -704), (207, 24), (249, -48)]),
  (15, 13, [(206, -2)]), (16, 17, []), (17, 19, [(125, -32), (125, -256), (133, 16), (133, 704)]),
  (8, 5, []), (8, 3, [(194, 3)]), (7, 7, []), (7, 5, [(212, -12)]), (8, 9, []),
  (9, 7, [(193, -12)]), (11, 7, [(217, -24)]), (13, 11, [(51, 12), (72, -8), (72, -64), (88, -6),
  (222, 12), (227, 6), (238, 8), (238, 64)]),
  (14, 13, [(80, 20), (80, 64), (154, -60), (175, -24), (219, -4), (219, -128), (226, 12)]),
  (12, 11, []), (16, 19, []), (15, 17, []), (17, 21, []), (10, 9, []), (14, 15, []),
  (14, 13, [(219, -48)]), (16, 17, [(220, 12)]),
  (14, 13, [(80, 36), (154, -24), (175, -12), (219, 48), (226, 6)]), (15, 17, []), (14, 15, []),
  (16, 17, [(82, 12), (101, 8), (101, 64), (124, 40), (124, 320), (220, 36)]),
  (14, 11, [(245, -16), (245, -128), (254, -48)]), (14, 9, [(32, 48), (47, 32), (47, 256),
  (53, 32), (53, 64), (80, 768), (154, -768), (205, -48), (219, 32), (219, 2944), (255, -32),
  (255, -64)])]

/-- Rows of the last stage from number 231. -/
def rows8 : List Row := [
  (12, 13, []), (11, 9, []), (11, 7, []), (13, 15, []), (13, 13, [(195, -6), (236, 6)]),
  (14, 17, []), (11, 11, []), (14, 15, [(239, 12)]), (15, 19, []), (13, 13, []), (13, 11, []),
  (13, 9, [(243, 6), (248, -3)]), (14, 13, []), (14, 11, [(245, 6)]), (15, 15, []),
  (17, 17, [(134, 48), (247, 12)]), (18, 21, [(126, -48)]), (14, 13, []),
  (17, 19, [(125, -16), (125, -128)]), (14, 13, [(251, 12)]), (15, 17, []), (21, 27, []),
  (21, 25, [(143, -8), (143, -64)]), (15, 15, []), (15, 13, [(141, 12)]),
  (16, 17, [(101, 12), (124, 32), (124, 64), (220, 12)]), (12, 7, [(241, -3)]),
  (13, 9, [(243, -24), (248, 18)]), (19, 23, []), (18, 17, []), (18, 15, []),
  (19, 19, [(127, 12)]), (19, 17, [(55, -56), (55, -64), (142, -24)])]

/-- Height, degree and entries of the generators of the last stage. -/
def rows : List Row :=
  rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8

/-- The contraction from number 0. -/
def contraction1 : List (List (ℕ × ℤ)) := [
  [], [], [], [(1, -480)], [], [(0, 480)], [(4, 480)], [], [(7, -480), (10, 960), (59, -1920)],
  [], [], [(56, 480)], [], [(12, 480)], [(2, 480)], [], [(10, 480), (59, -960)], [], [], [], [],
  [], [], [], [], [], [], [], [], [(27, 480)],
  [(45, -21600), (119, -720), (121, 720), (153, -720), (183, 720), (201, -1440)], [], []]

/-- The contraction from number 33. -/
def contraction2 : List (List (ℕ × ℤ)) := [
  [], [], [(160, -240)], [], [], [], [], [(130, 120)], [(131, -360)], [],
  [(31, -2160), (52, -240), (224, 480), (256, -720)], [(81, 240), (102, 1800), (207, -60)], [],
  [(121, -240)], [], [(47, -1440)], [], [(49, 120)], [(71, -4320), (171, -240), (174, -240)], [],
  [], [(42, -80), (138, -80)], [(34, 12)], [], [(61, -480)], [], [], [(59, 480)], [],
  [(9, 960), (56, -960)], [], [(15, -480)], [(144, -480), (160, -240)]]

/-- The contraction from number 66. -/
def contraction3 : List (List (ℕ × ℤ)) := [
  [(15, 240), (63, -120)], [(18, -120), (58, 240)], [], [], [(95, 240), (173, -960)], [], [],
  [(86, 480), (95, -2880), (97, -480), (113, 2880), (173, 6720)], [], [], [],
  [(71, -6720), (76, -960)], [(75, -480), (95, -480), (113, -480), (173, 960)],
  [(100, -240), (120, 720), (250, -240)], [(89, -240)], [],
  [(31, -1440), (224, 720), (228, 240), (256, -1440)], [], [], [], [], [(71, 44160), (76, -3840),
  (109, 240), (171, 1680), (174, 960), (182, -1200), (186, 240), (215, -480)],
  [(71, 11520), (171, 480), (174, -960), (182, 480), (215, 480)], [],
  [(119, 240), (121, -1680), (153, 240)], [], [], [], [(93, -480)], [], [], [],
  [(96, 240), (214, 240)]]

/-- The contraction from number 99. -/
def contraction4 : List (List (ℕ × ℤ)) := [
  [(75, -960), (95, 720), (97, 480), (173, -3360)], [], [(31, 640), (224, -240), (256, 240)], [],
  [(199, 240)], [], [(165, 240)], [], [(21, 120), (104, 120)], [], [], [(71, -63360), (76, 1920),
  (109, -480), (171, -1440), (174, -3840), (182, 1440), (215, 960)], [], [(111, 240)], [],
  [(23, 240), (83, 120), (155, -960)], [(24, -60), (25, 15), (84, -30)], [], [(85, 15)],
  [(116, 480), (198, -480)], [], [], [], [(53, 240)], [(45, 240)], [(31, -80)],
  [(102, 300), (207, -10)], [(38, -5)], [(262, 240)], [], [], [], []]

/-- The contraction from number 132. -/
def contraction5 : List (List (ℕ × ℤ)) := [
  [(108, -480)], [(102, 120)], [(37, -5)], [(39, 240), (42, -1200), (138, 480)], [(128, 10)],
  [(33, 120), (37, 285), (246, 720)], [], [(42, -480)], [],
  [(32, 120), (47, 720), (53, 240), (205, -120)], [], [(253, -40)], [], [], [(163, -240)], [],
  [(191, 960)], [], [], [(149, 240)], [(24, -120)], [],
  [(89, -240), (120, -4560), (216, -240), (225, 480)], [], [], [(85, -30), (156, -240)], [],
  [(17, -960)], [], [], [(161, 240)], [], []]

/-- The contraction from number 165. -/
def contraction6 : List (List (ℕ × ℤ)) := [
  [], [], [(166, 480)], [(164, 240)], [(21, 360), (104, 240)], [], [], [], [], [],
  [(158, -240), (199, -240)], [(119, 480), (121, -2640), (153, 240), (201, -1440)], [(19, 480)],
  [(20, -300), (22, -60)], [(20, 60), (22, 60)], [(23, 240), (83, 120), (155, -720)],
  [(68, 960), (75, 10560), (95, -3840), (113, 11520), (173, 1920)], [], [], [],
  [(91, -2400), (93, 2400), (111, 1440), (184, -480)], [], [], [(187, -480)],
  [(74, -240), (89, 720), (100, 480), (120, -31680), (216, -1920), (225, 3360)], [(69, -960)], [],
  [(147, 240), (163, -240)], [(213, -240)], [(209, 960)], [(198, -480)], [(91, 120), (93, -120)],
  [(92, 240)]]

/-- The contraction from number 198. -/
def contraction7 : List (List (ℕ × ℤ)) := [
  [], [], [(95, 240), (173, -1200)], [], [],
  [(32, -720), (47, -4320), (53, 10080), (202, -720), (205, 720)], [], [], [(205, -1440)], [],
  [(28, 480)], [], [(18, 120)], [(145, -480)], [(36, -240)], [], [], [], [], [(214, -120)],
  [(201, -240)], [(120, 240)], [(224, 240)], [(150, -240)], [(71, -7680), (171, -240)],
  [(172, 240), (242, 480)], [], [],
  [(89, 480), (120, -20160), (158, -480), (199, -480), (216, -960), (225, 2400)],
  [(71, 29760), (171, 1440), (174, -480), (182, 480), (215, 960)], [], [], []]

/-- The contraction from number 231. -/
def contraction8 : List (List (ℕ × ℤ)) := [
  [(85, 45), (106, -120)], [(24, 240), (25, -60)], [(26, -60)], [(108, 240), (170, -240)], [],
  [(198, -480), (235, 480)], [(83, -60), (155, 240)], [(71, 480)], [(72, 240)],
  [(113, 240), (173, -240)], [(257, -960)], [], [(242, 1440), (258, 240)], [], [(244, 480)], [],
  [(37, 20), (246, 240)], [(242, 1920), (258, 480)], [(49, -360), (204, -60)], [], [(250, 240)],
  [(140, 120)], [], [(229, -60), (244, -1440)], [(230, -30)], [], [], [],
  [(42, 720), (129, -120), (138, -240)], [], [], [], []]

/-- The contraction of the entries that raise the degree by `4`, times `2880`. -/
def contraction : List (List (ℕ × ℤ)) :=
  contraction1 ++ contraction2 ++ contraction3 ++ contraction4 ++ contraction5 ++
    contraction6 ++ contraction7 ++ contraction8

/-- The generators that the contraction leaves. -/
def survivors : List ℕ := [142, 260, 261, 263]

set_option maxRecDepth 100000 in
/-- The rows are those of the last stage. -/
theorem stageRows_lastStage : stageRows knightMoveLastStage = rows := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The contraction passes its check. -/
theorem contracts_rows : contracts rows contraction survivors 2880 = true := by
  decide +kernel

/-- The contraction check holds of the last stage. -/
theorem contracts_lastStage :
    contracts (stageRows knightMoveLastStage) contraction survivors 2880 = true := by
  rw [stageRows_lastStage]
  exact contracts_rows

set_option maxRecDepth 100000 in
/-- The places of the survivors. -/
theorem survivors_places : ∀ g ∈ survivors, g < rows.length ∧
    (((rowAt rows g).1 : ℤ) - 18, (rowAt rows g).2.1 - 16) ∈
      [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Each of the four bidegrees has a survivor, whose entries raise the degree by at least `8`. -/
theorem exists_survivor : ∀ c ∈ [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)],
    ∃ g ∈ survivors, g < rows.length ∧
      (((rowAt rows g).1 : ℤ) - 18, (rowAt rows g).2.1 - 16) = c ∧
      knightMoveLastStage.outBelow g ((rowAt rows g).1 + 1) ((rowAt rows g).2.1 + 8) = true ∧
      ∀ g' ∈ survivors,
        (rowAt rows g').1 = (rowAt rows g).1 → (rowAt rows g').2.1 = (rowAt rows g).2.1 →
          g' = g := by
  decide +kernel

/-- A row is that of the generator. -/
theorem rowAt_rows {g : ℕ} (hg : g < rows.length) : g < knightMoveLastStage.size ∧
    (rowAt rows g).1 = (knightMoveLastStage.gen g).height ∧
      (rowAt rows g).2.1 = (knightMoveLastStage.gen g).deg := by
  have h : g < knightMoveLastStage.size := by
    rwa [← stageRows_lastStage, length_stageRows] at hg
  rw [← stageRows_lastStage, rowAt_stageRows h]
  exact ⟨h, rfl, rfl⟩

variable (o : knightMoveDiagram.Orientation)

/-- **Off four bidegrees the second page is zero.** -/
theorem subsingleton_leePage_two {i j : ℤ}
    (h : (i, j) ∉ [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)]) :
    Subsingleton (leePage knightMoveDiagram o 2 i j) := by
  obtain ⟨hpos, hneg⟩ := card_sign_knightMoveDiagram o
  obtain ⟨ι, hι⟩ := exists_isSplit_knightMoveLastStage
  have ha := fun c => (knightMovePoints_a_b c).1
  have hb := fun c => (knightMovePoints_a_b c).2
  refine subsingleton_leePage_of_spannedBy (k := 2) (Q := knightMovePoints) rfl ?_
  refine SpannedBy.toStage (h' := i + 18) (p' := j + 16) ha hb (by omega) (by omega) ?_
  have hs : SpannedBy (knightMoveLastStage.diff (N := 76) 38)
      (knightMoveLastStage.complex 38 (ColourCycle.statePerm knightMovePoints)) (i + 18) (j + 16)
      (4 * ((2 : ℕ) : ℤ)) 0 := by
    refine spannedBy_of_contracts isSetting_knightMoveTable lastOK_knightMoveLastStage
      isFiltered_knightMoveLastStage contracts_lastStage (by norm_num) (Submodule.zero_mem _)
      fun g hg hh hd => ?_
    rw [if_neg]
    · rfl
    intro hl
    obtain ⟨hlt, hmem⟩ := survivors_places g hl
    obtain ⟨-, e1, e2⟩ := rowAt_rows hlt
    rw [e1, e2, hh, hd, add_sub_cancel_right, add_sub_cancel_right] at hmem
    exact h hmem
  have hs' := hs.of_isSplit isFiltered_knightMoveLastStage hι
    (fun _ _ _ hpq => complex_antitone _ _ hpq) (initialStage_diff_diff (Q := knightMovePoints)
      knightMoveOrientation rfl ha hb) (by norm_num)
  rw [map_zero] at hs' ⊢
  exact hs'

/-- **In each of the four bidegrees the second page is a line.** -/
theorem finrank_leePage_two {i j : ℤ}
    (h : (i, j) ∈ [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)]) :
    Module.finrank ℚ (leePage knightMoveDiagram o 2 i j) = 1 := by
  obtain ⟨hpos, hneg⟩ := card_sign_knightMoveDiagram o
  obtain ⟨ι, hι⟩ := exists_isSplit_knightMoveLastStage
  have ha := fun c => (knightMovePoints_a_b c).1
  have hb := fun c => (knightMovePoints_a_b c).2
  obtain ⟨g, hgl, hgr, hgc, hout, huniq⟩ := exists_survivor _ h
  obtain ⟨hg, e1, e2⟩ := rowAt_rows hgr
  rw [e1, e2, Prod.mk.injEq] at hgc
  obtain ⟨hgi, hgj⟩ := hgc
  rw [e1, e2] at hout
  have hπ := isSetting_knightMoveTable
  have hlast := lastOK_knightMoveLastStage
  have hT := isFiltered_knightMoveLastStage
  have hd0 := initialStage_diff_diff (Q := knightMovePoints) knightMoveOrientation rfl ha hb
  have hv : basisChain 76 g ∈ knightMoveLastStage.complex 38
      (ColourCycle.statePerm knightMovePoints) (i + 18) (j + 16) := by
    have := knightMoveLastStage.basisChain_mem hπ hlast hg
    rwa [show ((knightMoveLastStage.gen g).height : ℤ) = i + 18 by omega,
      show (knightMoveLastStage.gen g).deg = j + 16 by omega] at this
  have hdv : knightMoveLastStage.diff 38 (basisChain 76 g) ∈ knightMoveLastStage.complex 38
      (ColourCycle.statePerm knightMovePoints) (i + 18 + 1) (j + 16 + 8) := by
    have := knightMoveLastStage.diff_basisChain_mem hπ hlast hg hout
    rwa [show (((knightMoveLastStage.gen g).height + 1 : ℕ) : ℤ) = i + 18 + 1 by omega,
      show (knightMoveLastStage.gen g).deg + 8 = j + 16 + 8 by omega] at this
  obtain ⟨z, hz, hzv⟩ := exists_toStage_eq (o := o) (h := i) (p := j) (by omega) (by omega)
    (hι.map_mem _ _ _ hv)
  refine finrank_leePage_eq_one (k := 2) (Q := knightMovePoints) rfl hz ?_ (fun b hbm hmem => ?_) ?_
  · rw [← toStage_mem_iff (h' := i + 18 + 1) (p' := j + 16 + 8) (by omega)
      (by push_cast; omega), ← initialStage_diff_toStage ha hb, hzv]
    show initialStage.diff 38 (ι _) ∈ _
    rw [hι.chain _ _ _ hv]
    exact hι.map_mem _ _ _ hdv
  · have hbm' : toStage b ∈ initialStage.complex knightMoveDiagram.numCrossings
        (ColourCycle.statePerm knightMovePoints) (i + 18 - 1) (j + 9) :=
      (toStage_mem_iff (Q := knightMovePoints) (o := o) (h := i - 1)
        (p := j - 4 * ((2 : ℕ) : ℤ) + 1) (by omega) (by push_cast; omega)).2 hbm
    refine hι.not_mem_boundary hT hd0 (h := i + 18) (p := j + 9) (q := j + 17)
      (by omega) (hT.anti _ _ _ (by omega) hv) (fun w hw => ?_)
      (b := toStage b) hbm' ?_
    · have := not_boundary_of_contracts hπ hlast contracts_lastStage (h := i + 18 - 1) (r := 8)
        le_rfl hgl (w := w)
        (by rwa [show (knightMoveLastStage.gen g).deg - 8 + 1 = j + 9 by omega])
      rwa [sub_add_cancel, show (knightMoveLastStage.gen g).deg + 1 = j + 17 by omega] at this
    · rw [← hzv]
      show toStage z - initialStage.diff knightMoveDiagram.numCrossings (toStage b) ∈ _
      rw [initialStage_diff_toStage ha hb, ← map_sub]
      exact (toStage_mem_iff (Q := knightMovePoints) (o := o) (h := i) (p := j + 1) (by omega)
        (by omega)).2 hmem
  · refine SpannedBy.toStage (h' := i + 18) (p' := j + 16) ha hb (by omega) (by omega) ?_
    rw [hzv]
    refine (spannedBy_of_contracts hπ hlast hT contracts_lastStage (by norm_num) hv
      fun g' hg' hh hd => ?_).of_isSplit hT hι (fun _ _ _ hpq => complex_antitone _ _ hpq) hd0
      (by norm_num)
    rw [valueAt_basisChain]
    by_cases hl : g' ∈ survivors
    · obtain ⟨-, f1, f2⟩ := rowAt_rows (g := g') (survivors_places g' hl).1
      rw [if_pos hl, if_pos]
      exact huniq g' hl (by omega) (by omega)
    · rw [if_neg hl, if_neg]
      rintro rfl
      exact hl hgl

/-- The second differential joins the lines at `(1, 1)` and `(2, 9)`. -/
theorem bijective_leePageDifferential_two :
    Function.Bijective (leePageDifferential knightMoveDiagram o 2 1 1) := by
  have h1 : Module.finrank ℚ (leePage knightMoveDiagram o 2 1 1) = 1 :=
    finrank_leePage_two o (by decide)
  have h2 : Module.finrank ℚ (leePage knightMoveDiagram o 2 (1 + 1) (1 + 4 * ((2 : ℕ) : ℤ))) = 1 :=
    finrank_leePage_two o (by decide)
  have hne : leePageDifferential knightMoveDiagram o 2 1 1 ≠ 0 :=
    Knot.leePageDifferential_knightMoveDiagram_ne_zero o
  exact bijective_of_ne_zero_of_finrank_eq_one h1 h2 hne

/-- **From the third page on only `(0, -1)` and `(0, 1)` are left.** -/
theorem leePage_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (∀ i j : ℤ, (i, j) ∉ [((0 : ℤ), (-1 : ℤ)), (0, 1)] →
      Subsingleton (leePage knightMoveDiagram o k i j)) ∧
    ∀ i j : ℤ, (i, j) ∈ [((0 : ℤ), (-1 : ℤ)), (0, 1)] →
      Module.finrank ℚ (leePage knightMoveDiagram o k i j) = 1 := by
  have hoff : ∀ i j : ℤ, (i = 1 ∨ i = -1) → (j ≠ 1 ∨ i = -1) →
      (i, j) ∉ [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)] := by
    intro i j hi hj
    simp
    omega
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨hinj, hsurj⟩ := bijective_leePageDifferential_two o
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · by_cases h4 : (i, j) ∈ [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)]
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or] at h4 hij
        rcases h4 with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd h hij.1
        · exact absurd h hij.2
        · exact subsingleton_leePage_succ_of_injective o hinj
        · exact subsingleton_leePage_succ_of_surjective (i := 1) (j := 1) o hsurj
      · exact subsingleton_leePage_succ o (subsingleton_leePage_two o h4)
    · have h4 : i = 0 ∧ (j = -1 ∨ j = 1) := by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
        omega
      rw [finrank_leePage_succ o
        (subsingleton_leePage_two o (hoff _ _ (by omega) (Or.inr (by omega))))
        (subsingleton_leePage_two o (hoff _ _ (by omega) (Or.inl (by omega))))]
      refine finrank_leePage_two o ?_
      rcases h4 with ⟨rfl, rfl | rfl⟩ <;> decide
  | succ k hk ih =>
    refine ⟨fun i j hij => subsingleton_leePage_succ o (ih.1 i j hij), fun i j hij => ?_⟩
    have h4 : i = 0 := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
      omega
    rw [finrank_leePage_succ o (ih.1 _ _ ?_) (ih.1 _ _ ?_), ih.2 i j hij] <;>
    · simp
      omega

end KnightMove

end FurtherTheory

end
