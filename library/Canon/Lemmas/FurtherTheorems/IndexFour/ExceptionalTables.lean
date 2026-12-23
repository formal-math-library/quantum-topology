import Canon.Lemmas.FurtherTheorems.IndexFour.FastCheck
import Canon.Lemmas.Subfactor.ADE.ArmGraph

/-!
# The cap-free eigenfunctions of the extended diagrams `E₆`, `E₇` and `E₈`

On the extended diagram of `E₆` a table of twelve orbits gives a cap-free function on the closed
walks of length `6` that changes its sign under rotation. On those of `E₇` and `E₈` tables of
thirty-seven and of two hundred and seventy orbits give cap-free functions on the closed walks of
length `8` and `12` that are invariant under rotation. The tables solve the linear equations of
the caps and of the rotation, which determine them up to a factor; their checks are done by
evaluation in the kernel.

## Main definitions

* `FurtherTheorems.IndexFour.fieldE6`, `fieldE7`, `fieldE8`: the functions.
-/

open Subfactor Subfactor.WalkTable

namespace FurtherTheorems.IndexFour

/-- The values at one walk of each orbit, for the extended diagram of `E₆`. -/
def treeE6 : Tree :=
  (.node (.node (.node (.node .nil 22743 (1, 0, 0, 0) .nil) 23429 (-1, 0, 0, 0) (.node .nil 41567
  (1, 0, 0, 0) .nil)) 41665 (-1, 0, 0, 0) (.node (.node .nil 42351 (1, 0, 0, 0) .nil) 46369 (-1,
  0, 0, 0) .nil)) 46565 (1, 0, 0, 0) (.node (.node (.node .nil 47937 (-1, 0, 0, 0) .nil) 89987
  (-1, 0, 0, 0) .nil) 90085 (1, 0, 0, 0) (.node (.node .nil 90673 (1, 0, 0, 0) .nil) 100277 (-1,
  0, 0, 0) .nil)))

/-- The values at one walk of each orbit, for the extended diagram of `E₇`. -/
def treeE7 : Tree :=
  (.node (.node (.node (.node (.node (.node .nil 2737800 (1, 0, 0, 0) .nil) 2750088 (-1, 0, 0, 0)
  .nil) 5060817 (1, 0, 0, 0) (.node .nil 5062353 (-1, 0, 0, 0) .nil)) 5125201 (-1, 0, 0, 0) (.node
  (.node (.node .nil 5125329 (1, 0, 0, 0) .nil) 5126353 (-2, 0, 0, 0) .nil) 5127889 (1, 0, 0, 0)
  (.node .nil 5134545 (2, 0, 0, 0) .nil))) 5223505 (1, 0, 0, 0) (.node (.node (.node (.node .nil
  5223633 (-1, 0, 0, 0) .nil) 5224657 (1, 0, 0, 0) .nil) 7448218 (-1, 0, 0, 0) (.node .nil 7456410
  (2, 0, 0, 0) .nil)) 7456538 (-1, 0, 0, 0) (.node (.node .nil 7456730 (-1, 0, 0, 0) .nil) 7457562
  (1, 0, 0, 0) (.node .nil 7468698 (-1, 0, 0, 0) .nil)))) 7468826 (1, 0, 0, 0) (.node (.node
  (.node (.node (.node .nil 7521946 (-2, 0, 0, 0) .nil) 7522074 (1, 0, 0, 0) .nil) 7522266 (1, 0,
  0, 0) (.node .nil 7523098 (-1, 0, 0, 0) .nil)) 7531290 (1, 0, 0, 0) (.node (.node (.node .nil
  8234650 (1, 0, 0, 0) .nil) 8234778 (1, 0, 0, 0) .nil) 8234970 (-2, 0, 0, 0) (.node .nil 8242842
  (-1, 0, 0, 0) .nil))) 8242970 (-1, 0, 0, 0) (.node (.node (.node (.node .nil 8243162 (2, 0, 0,
  0) .nil) 8243994 (1, 0, 0, 0) .nil) 9846499 (-1, 0, 0, 0) (.node .nil 15612131 (1, 0, 0, 0)
  .nil)) 15613667 (-2, 0, 0, 0) (.node (.node .nil 15620323 (-1, 0, 0, 0) .nil) 15620451 (1, 0, 0,
  0) (.node .nil 15621475 (-1, 0, 0, 0) .nil)))))

/-- The values at one walk of each orbit, for the extended diagram of `E₈`. -/
def treeE8 : Tree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 39716504100 (1, 0, 0, 0)
  .nil) 39717566982 (-1, 0, 0, 0) .nil) 74148632920 (1, 0, 0, 0) (.node .nil 74148751018 (-1, 0,
  0, 0) .nil)) 74923473898 (-1, 0, 0, 0) (.node (.node .nil 74923591996 (1, 0, 0, 0) .nil)
  75009567340 (1, 0, 0, 0) (.node .nil 75009685438 (-1, 0, 0, 0) .nil))) 75019000438 (-1, 0, 0, 0)
  (.node (.node (.node .nil 75019000600 (1, 0, 0, 0) .nil) 75019002058 (-1, 0, 0, 0) (.node .nil
  75019015180 (1, 0, 0, 0) .nil)) 75019133278 (-2, 0, 0, 0) (.node (.node .nil 75019251376 (1, 0,
  0, 0) .nil) 75020196160 (2, 0, 0, 0) (.node .nil 75028566376 (1, 0, 0, 0) .nil)))) 75028566538
  (-1, 0, 0, 0) (.node (.node (.node (.node (.node .nil 75028567996 (1, 0, 0, 0) .nil) 75028581118
  (-1, 0, 0, 0) .nil) 75028699216 (1, 0, 0, 0) (.node .nil 109441578062 (-1, 0, 0, 0) .nil))
  109441591184 (1, 0, 0, 0) (.node (.node .nil 109451144000 (1, 0, 0, 0) .nil) 109451157122 (-1,
  0, 0, 0) (.node .nil 109452192140 (1, 0, 0, 0) .nil))) 109452192302 (-1, 0, 0, 0) (.node (.node
  (.node .nil 109452193760 (1, 0, 0, 0) .nil) 109452206882 (-2, 0, 0, 0) (.node .nil 109452220004
  (1, 0, 0, 0) .nil)) 109452324980 (2, 0, 0, 0) (.node (.node .nil 109453255022 (-1, 0, 0, 0)
  .nil) 109453255184 (1, 0, 0, 0) (.node .nil 109453256642 (-1, 0, 0, 0) .nil))))) 109453269764
  (1, 0, 0, 0) (.node (.node (.node (.node (.node (.node .nil 110216419040 (1, 0, 0, 0) .nil)
  110216432162 (-1, 0, 0, 0) .nil) 110225984978 (-1, 0, 0, 0) (.node .nil 110225998100 (1, 0, 0,
  0) .nil)) 110227033118 (-1, 0, 0, 0) (.node (.node .nil 110227033280 (1, 0, 0, 0) .nil)
  110227034738 (-1, 0, 0, 0) (.node .nil 110227047860 (2, 0, 0, 0) .nil))) 110227060982 (-1, 0, 0,
  0) (.node (.node (.node .nil 110227165958 (-2, 0, 0, 0) .nil) 110228096000 (1, 0, 0, 0) (.node
  .nil 110228096162 (-1, 0, 0, 0) .nil)) 110228097620 (1, 0, 0, 0) (.node (.node .nil 110228110742
  (-1, 0, 0, 0) .nil) 110311932458 (-1, 0, 0, 0) (.node .nil 110311932620 (1, 0, 0, 0) .nil))))
  110311945580 (1, 0, 0, 0) (.node (.node (.node (.node (.node .nil 110311945742 (-1, 0, 0, 0)
  .nil) 110311947200 (1, 0, 0, 0) .nil) 110312063678 (-1, 0, 0, 0) (.node .nil 110312063840 (1, 0,
  0, 0) .nil)) 110312065298 (-1, 0, 0, 0) (.node (.node .nil 110312078420 (-1, 0, 0, 0) .nil)
  110312091542 (2, 0, 0, 0) (.node .nil 110313126560 (2, 0, 0, 0) .nil))) 110313126722 (-2, 0, 0,
  0) (.node (.node (.node .nil 110313128180 (2, 0, 0, 0) .nil) 110313154424 (-2, 0, 0, 0) (.node
  .nil 110314189442 (-1, 0, 0, 0) .nil)) 110314189604 (1, 0, 0, 0) (.node (.node .nil 110314191062
  (-1, 0, 0, 0) .nil) 110314204184 (1, 0, 0, 0) (.node .nil 110322692498 (-2, 0, 0, 0) .nil))))))
  110322692660 (2, 0, 0, 0) (.node (.node (.node (.node (.node (.node (.node .nil 110322694118
  (-2, 0, 0, 0) .nil) 110322720362 (2, 0, 0, 0) .nil) 110398025900 (1, 0, 0, 0) (.node .nil
  110398026062 (-1, 0, 0, 0) .nil)) 110398039022 (-1, 0, 0, 0) (.node (.node .nil 110398039184 (1,
  0, 0, 0) .nil) 110398040642 (-1, 0, 0, 0) (.node .nil 110398157120 (1, 0, 0, 0) .nil)))
  110398157282 (-1, 0, 0, 0) (.node (.node (.node .nil 110398158740 (1, 0, 0, 0) .nil)
  110398171862 (2, 0, 0, 0) (.node .nil 110398184984 (-3, 0, 0, 0) .nil)) 110399220002 (-1, 0, 0,
  0) (.node (.node .nil 110399220164 (1, 0, 0, 0) .nil) 110399221622 (-1, 0, 0, 0) (.node .nil
  110399234744 (-2, 0, 0, 0) .nil)))) 110399247866 (3, 0, 0, 0) (.node (.node (.node (.node (.node
  .nil 110399352842 (2, 0, 0, 0) .nil) 144659161938 (-1, 0, 0, 0) .nil) 144659280036 (1, 0, 0, 0)
  (.node .nil 144745138902 (-1, 0, 0, 0) .nil)) 144745140360 (1, 0, 0, 0) (.node (.node .nil
  144745255380 (1, 0, 0, 0) .nil) 144745255542 (-1, 0, 0, 0) (.node .nil 144745257000 (2, 0, 0, 0)
  .nil))) 144745258458 (-1, 0, 0, 0) (.node (.node (.node .nil 144745270122 (-2, 0, 0, 0) .nil)
  144745373478 (-1, 0, 0, 0) (.node .nil 144745373640 (1, 0, 0, 0) .nil)) 144745375098 (-1, 0, 0,
  0) (.node (.node .nil 144754690098 (-1, 0, 0, 0) .nil) 144754690260 (1, 0, 0, 0) (.node .nil
  144754703220 (1, 0, 0, 0) .nil))))) 144754703382 (-1, 0, 0, 0) (.node (.node (.node (.node
  (.node (.node .nil 144754704840 (-1, 0, 0, 0) .nil) 144754706298 (2, 0, 0, 0) .nil) 144754821318
  (-2, 0, 0, 0) (.node .nil 144754821480 (2, 0, 0, 0) .nil)) 144754824396 (-2, 0, 0, 0) (.node
  (.node .nil 144754939416 (1, 0, 0, 0) .nil) 144754939578 (-1, 0, 0, 0) (.node .nil 144754941036
  (1, 0, 0, 0) .nil))) 144755884200 (2, 0, 0, 0) (.node (.node (.node .nil 144755884362 (-2, 0, 0,
  0) .nil) 144755887278 (2, 0, 0, 0) (.node .nil 144764256036 (1, 0, 0, 0) .nil)) 144764256198
  (-1, 0, 0, 0) (.node (.node .nil 144764269158 (-1, 0, 0, 0) .nil) 144764269320 (1, 0, 0, 0)
  (.node .nil 144764270778 (2, 0, 0, 0) .nil)))) 144764272236 (-3, 0, 0, 0) (.node (.node (.node
  (.node (.node .nil 144764387256 (1, 0, 0, 0) .nil) 144764387418 (-1, 0, 0, 0) .nil) 144764388876
  (-2, 0, 0, 0) (.node .nil 144764390334 (3, 0, 0, 0) .nil)) 144764401998 (2, 0, 0, 0) (.node
  (.node .nil 145518902256 (1, 0, 0, 0) .nil) 145518915378 (-1, 0, 0, 0) (.node .nil 145518915540
  (1, 0, 0, 0) .nil))) 145518916998 (-4, 0, 0, 0) (.node (.node (.node .nil 145519965138 (-1, 0,
  0, 0) .nil) 145519965300 (1, 0, 0, 0) (.node .nil 145519978260 (1, 0, 0, 0) .nil)) 145519978422
  (-1, 0, 0, 0) (.node (.node .nil 145519979880 (4, 0, 0, 0) .nil) 145519981338 (-3, 0, 0, 0)
  (.node .nil 145520096358 (1, 0, 0, 0) .nil))))))) 145520096520 (-1, 0, 0, 0) (.node (.node
  (.node (.node (.node (.node (.node (.node .nil 145520097978 (-2, 0, 0, 0) .nil) 145520099436 (3,
  0, 0, 0) .nil) 145520111100 (2, 0, 0, 0) (.node .nil 145520214456 (-2, 0, 0, 0) .nil))
  145520214618 (2, 0, 0, 0) (.node (.node .nil 145520216076 (-2, 0, 0, 0) .nil) 145529531076 (2,
  0, 0, 0) (.node .nil 145529531238 (-2, 0, 0, 0) .nil))) 145529544198 (-2, 0, 0, 0) (.node (.node
  (.node .nil 145529544360 (2, 0, 0, 0) .nil) 145529545818 (-2, 0, 0, 0) (.node .nil 145529780394
  (2, 0, 0, 0) .nil)) 145529780556 (-2, 0, 0, 0) (.node (.node .nil 145529782014 (2, 0, 0, 0)
  .nil) 145539097014 (-1, 0, 0, 0) (.node .nil 145539097176 (1, 0, 0, 0) .nil)))) 145539110136 (1,
  0, 0, 0) (.node (.node (.node (.node (.node .nil 145539110298 (-1, 0, 0, 0) .nil) 145539111756
  (-2, 0, 0, 0) .nil) 145539113214 (3, 0, 0, 0) (.node .nil 145539228234 (-1, 0, 0, 0) .nil))
  145539228396 (1, 0, 0, 0) (.node (.node .nil 145539229854 (2, 0, 0, 0) .nil) 145539231312 (-3,
  0, 0, 0) (.node .nil 145539242976 (-2, 0, 0, 0) .nil))) 145615624518 (-2, 0, 0, 0) (.node (.node
  (.node .nil 145615624680 (2, 0, 0, 0) .nil) 145615637640 (2, 0, 0, 0) (.node .nil 145615637802
  (-2, 0, 0, 0) .nil)) 145615639260 (2, 0, 0, 0) (.node (.node .nil 145615873836 (-2, 0, 0, 0)
  .nil) 145615873998 (2, 0, 0, 0) (.node .nil 145615875456 (-2, 0, 0, 0) .nil))))) 146293743234
  (-1, 0, 0, 0) (.node (.node (.node (.node (.node (.node .nil 146293756356 (1, 0, 0, 0) .nil)
  146293756518 (-1, 0, 0, 0) .nil) 146293757976 (3, 0, 0, 0) (.node .nil 146293759434 (-2, 0, 0,
  0) .nil)) 146294806116 (1, 0, 0, 0) (.node (.node .nil 146294806278 (-1, 0, 0, 0) .nil)
  146294819238 (-1, 0, 0, 0) (.node .nil 146294819400 (1, 0, 0, 0) .nil))) 146294820858 (-3, 0, 0,
  0) (.node (.node (.node .nil 146294822316 (2, 0, 0, 0) .nil) 146294937336 (-2, 0, 0, 0) (.node
  .nil 146294937498 (2, 0, 0, 0) .nil)) 146294940414 (-2, 0, 0, 0) (.node (.node .nil 146295055434
  (3, 0, 0, 0) .nil) 146295055596 (-3, 0, 0, 0) (.node .nil 146295057054 (3, 0, 0, 0) .nil))))
  146304372054 (-1, 0, 0, 0) (.node (.node (.node (.node (.node .nil 146304372216 (1, 0, 0, 0)
  .nil) 146304385176 (1, 0, 0, 0) .nil) 146304385338 (-1, 0, 0, 0) (.node .nil 146304386796 (3, 0,
  0, 0) .nil)) 146304388254 (-2, 0, 0, 0) (.node (.node .nil 146304503274 (2, 0, 0, 0) .nil)
  146304503436 (-2, 0, 0, 0) (.node .nil 146304506352 (2, 0, 0, 0) .nil))) 146304621372 (-3, 0, 0,
  0) (.node (.node (.node .nil 146304621534 (3, 0, 0, 0) .nil) 146304622992 (-3, 0, 0, 0) (.node
  .nil 146305566156 (-2, 0, 0, 0) .nil)) 146305566318 (2, 0, 0, 0) (.node (.node .nil 146305569234
  (-2, 0, 0, 0) .nil) 179961659896 (1, 0, 0, 0) (.node .nil 179961673018 (-4, 0, 0, 0) .nil))))))
  179962722778 (1, 0, 0, 0) (.node (.node (.node (.node (.node (.node (.node .nil 179962722940
  (-3, 0, 0, 0) .nil) 179962735900 (2, 0, 0, 0) .nil) 179962749022 (-3, 0, 0, 0) (.node .nil
  179962853998 (-2, 0, 0, 0) .nil)) 179963785660 (-2, 0, 0, 0) (.node (.node .nil 179963798782 (2,
  0, 0, 0) .nil) 180047753338 (-2, 0, 0, 0) (.node .nil 180047766460 (2, 0, 0, 0) .nil)))
  180047766622 (-2, 0, 0, 0) (.node (.node (.node .nil 180049879102 (2, 0, 0, 0) .nil)
  180049879264 (-2, 0, 0, 0) (.node .nil 180049892224 (-2, 0, 0, 0) .nil)) 180049892386 (2, 0, 0,
  0) (.node (.node .nil 180049893844 (-2, 0, 0, 0) .nil) 180133846780 (1, 0, 0, 0) (.node .nil
  180133859902 (2, 0, 0, 0) .nil)))) 180133860226 (-2, 0, 0, 0) (.node (.node (.node (.node (.node
  .nil 180133873024 (-3, 0, 0, 0) .nil) 180133873186 (3, 0, 0, 0) .nil) 180134909662 (-1, 0, 0, 0)
  (.node .nil 180134909824 (3, 0, 0, 0) .nil)) 180134922784 (-2, 0, 0, 0) (.node (.node .nil
  180134923108 (2, 0, 0, 0) .nil) 180134935906 (3, 0, 0, 0) (.node .nil 180134936068 (-3, 0, 0, 0)
  .nil))) 180135040882 (2, 0, 0, 0) (.node (.node (.node .nil 180135041206 (-2, 0, 0, 0) .nil)
  180822594316 (2, 0, 0, 0) (.node .nil 180822607438 (-2, 0, 0, 0) .nil)) 180822607600 (2, 0, 0,
  0) (.node (.node .nil 180822609058 (-2, 0, 0, 0) .nil) 180824720080 (-2, 0, 0, 0) (.node .nil
  180824720242 (2, 0, 0, 0) .nil))))) 180824733202 (2, 0, 0, 0) (.node (.node (.node (.node (.node
  (.node .nil 180824733364 (-2, 0, 0, 0) .nil) 180824734822 (2, 0, 0, 0) .nil) 186935228698 (-1,
  0, 0, 0) (.node .nil 186935241820 (3, 0, 0, 0) .nil)) 186935254942 (-2, 0, 0, 0) (.node (.node
  .nil 186936291580 (-2, 0, 0, 0) .nil) 186936291742 (2, 0, 0, 0) (.node .nil 186936317824 (2, 0,
  0, 0) .nil))) 186936317986 (-2, 0, 0, 0) (.node (.node (.node .nil 186937354462 (3, 0, 0, 0)
  .nil) 186937354786 (-3, 0, 0, 0) (.node .nil 186937367584 (-3, 0, 0, 0) .nil)) 187021322140 (1,
  0, 0, 0) (.node (.node .nil 187021335262 (-3, 0, 0, 0) .nil) 187021348384 (2, 0, 0, 0) (.node
  .nil 187021348546 (-2, 0, 0, 0) .nil)))) 187022385022 (2, 0, 0, 0) (.node (.node (.node (.node
  .nil 187022385184 (-2, 0, 0, 0) .nil) 187022411266 (-2, 0, 0, 0) (.node .nil 187022411428 (2, 0,
  0, 0) .nil)) 187023447904 (-3, 0, 0, 0) (.node (.node .nil 187023448228 (3, 0, 0, 0) .nil)
  187023461026 (3, 0, 0, 0) (.node .nil 187023461350 (-3, 0, 0, 0) .nil))) 187031950960 (-2, 0, 0,
  0) (.node (.node (.node .nil 187031951122 (2, 0, 0, 0) .nil) 187031977204 (2, 0, 0, 0) (.node
  .nil 187031977366 (-2, 0, 0, 0) .nil)) 271054020470 (-2, 0, 0, 0) (.node (.node .nil
  271063469768 (3, 0, 0, 0) .nil) 271140113912 (2, 0, 0, 0) (.node .nil 271140114074 (-2, 0, 0, 0)
  .nil))))))))

/-- The function of the extended diagram of `E₆`. -/
noncomputable def fieldE6 : (ZMod 6 → Fin (2 + 2 + 2 + 1)) → ℂ :=
  field (-1) treeE6 Neg.neg

/-- The function of the extended diagram of `E₇`. -/
noncomputable def fieldE7 : (ZMod 8 → Fin (3 + 3 + 1 + 1)) → ℂ :=
  field 1 treeE7 id

/-- The function of the extended diagram of `E₈`. -/
noncomputable def fieldE8 : (ZMod 12 → Fin (5 + 2 + 1 + 1)) → ℂ :=
  field 1 treeE8 id

/-- The table for `E₆` passes all its equations. -/
theorem check_treeE6 : (treeE6.keys.all fun c => Nat.blt c (7 ^ 6) &&
    fastCheck 7 6 treeE6 Neg.neg (fun a b => decide (ArmRel 2 2 a b)) 6 c) = true := by
  decide +kernel

/-- The table for `E₇` passes all its equations. -/
theorem check_treeE7 : (treeE7.keys.all fun c => Nat.blt c (8 ^ 8) &&
    fastCheck 8 8 treeE7 id (fun a b => decide (ArmRel 3 3 a b)) 8 c) = true := by
  decide +kernel

/-- The table for `E₈` passes all its equations. -/
theorem check_treeE8 : (treeE8.keys.all fun c => Nat.blt c (9 ^ 12) &&
    fastCheck 9 12 treeE8 id (fun a b => decide (ArmRel 5 2 a b)) 12 c) = true := by
  decide +kernel

/-- **The function of the extended diagram of `E₆` is cap-free.** -/
theorem isCapFree_fieldE6 :
    CupInsertion.IsCapFree (fun a b : Fin (2 + 2 + 2 + 1) => ArmRel 2 2 a.val b.val)
      fieldE6 (-1) :=
  have : NeZero 6 := ⟨by norm_num⟩
  isCapFree_field (adjB := fun a b => decide (ArmRel 2 2 a b))
    (fun _ _ h => of_decide_eq_true h) (by norm_num) (by norm_num)
    (fun c => by simp only [eval, Prod.fst_neg, Prod.snd_neg]; push_cast; ring)
    (check_of_fastCheck check_treeE6)

/-- **The function of the extended diagram of `E₇` is cap-free.** -/
theorem isCapFree_fieldE7 :
    CupInsertion.IsCapFree (fun a b : Fin (3 + 3 + 1 + 1) => ArmRel 3 3 a.val b.val)
      fieldE7 1 :=
  have : NeZero 8 := ⟨by norm_num⟩
  isCapFree_field (adjB := fun a b => decide (ArmRel 3 3 a b))
    (fun _ _ h => of_decide_eq_true h) (by norm_num) one_ne_zero (fun c => (one_mul _).symm)
    (check_of_fastCheck check_treeE7)

/-- **The function of the extended diagram of `E₈` is cap-free.** -/
theorem isCapFree_fieldE8 :
    CupInsertion.IsCapFree (fun a b : Fin (5 + 2 + 1 + 1) => ArmRel 5 2 a.val b.val)
      fieldE8 1 :=
  have : NeZero 12 := ⟨by norm_num⟩
  isCapFree_field (adjB := fun a b => decide (ArmRel 5 2 a b))
    (fun _ _ h => of_decide_eq_true h) (by norm_num) one_ne_zero (fun c => (one_mul _).symm)
    (check_of_fastCheck check_treeE8)

/-- The function of the extended diagram of `E₆` at the climbs to two tips. -/
theorem fieldE6_climb :
    fieldE6 ![0, 1, 2, 3, 2, 1] = 1 ∧ fieldE6 ![0, 1, 2, 5, 2, 1] = -1 := by
  constructor <;>
    unfold fieldE6 field <;>
    [rw [show value 7 6 treeE6 Neg.neg 6 (code 7 (digits (L := 6) (n := 2 + 2 + 2 + 1)
        (![0, 1, 2, 3, 2, 1] : Fin 6 → Fin 7))) = (1, 0, 0, 0) by decide +kernel];
     rw [show value 7 6 treeE6 Neg.neg 6 (code 7 (digits (L := 6) (n := 2 + 2 + 2 + 1)
        (![0, 1, 2, 5, 2, 1] : Fin 6 → Fin 7))) = (-1, 0, 0, 0) by decide +kernel]] <;>
    simp [eval]

/-- The function of the extended diagram of `E₇` at the climbs to two tips. -/
theorem fieldE7_climb :
    fieldE7 ![0, 1, 2, 3, 4, 3, 2, 1] = 1 ∧ fieldE7 ![0, 1, 2, 3, 7, 3, 2, 1] = -1 := by
  constructor <;>
    unfold fieldE7 field <;>
    [rw [show value 8 8 treeE7 id 8 (code 8 (digits (L := 8) (n := 3 + 3 + 1 + 1)
        (![0, 1, 2, 3, 4, 3, 2, 1] : Fin 8 → Fin 8))) = (1, 0, 0, 0) by decide +kernel];
     rw [show value 8 8 treeE7 id 8 (code 8 (digits (L := 8) (n := 3 + 3 + 1 + 1)
        (![0, 1, 2, 3, 7, 3, 2, 1] : Fin 8 → Fin 8))) = (-1, 0, 0, 0) by decide +kernel]] <;>
    simp [eval]

/-- The function of the extended diagram of `E₈` at the climbs to two tips. -/
theorem fieldE8_climb :
    fieldE8 ![0, 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1] = 1 ∧
      fieldE8 ![0, 1, 2, 3, 4, 5, 8, 5, 4, 3, 2, 1] = -1 := by
  constructor <;>
    unfold fieldE8 field <;>
    [rw [show value 9 12 treeE8 id 12 (code 9 (digits (L := 12) (n := 5 + 2 + 1 + 1)
        (![0, 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1] : Fin 12 → Fin 9))) = (1, 0, 0, 0) by
          decide +kernel];
     rw [show value 9 12 treeE8 id 12 (code 9 (digits (L := 12) (n := 5 + 2 + 1 + 1)
        (![0, 1, 2, 3, 4, 5, 8, 5, 4, 3, 2, 1] : Fin 12 → Fin 9))) = (-1, 0, 0, 0) by
          decide +kernel]] <;>
    simp [eval]

end FurtherTheorems.IndexFour
