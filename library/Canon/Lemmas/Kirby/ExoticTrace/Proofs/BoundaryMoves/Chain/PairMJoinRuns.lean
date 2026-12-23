/-
Checked moves to drawings of the code of S_M blown down along D and the position of L_M.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairPositions
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleMPositions
import Canon.Lemmas.FurtherNotions.WidePolygons

/-!
# Moves to drawings of the code of `S_M` blown down along `D` and the position of `L_M`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.pairMJoinLeft_run`, `Kirby.ExoticTrace.Chain.pairMJoinRight_run`: the
  checked runs.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Kirby.ExoticTrace.Chain

/-- The checked moves from `tripleMAtDTurned` to a drawing of the code. -/
def pairMJoinLeftSteps : List Step :=
  [.delete 0 1, .delete 0 0, .delete 0 0, .delete 0 2, .delete 0 0, .delete 0 2, .delete 0 2,
   .insert 0 0 (1753357000, -64436000, 2321741000), .delete 0 1, .delete 0 5, .delete 0 0,
   .delete 0 4, .delete 0 13, .delete 0 3, .delete 0 0, .delete 0 1, .delete 0 0, .delete 0 0,
   .delete 0 0, .delete 0 0, .delete 0 0, .delete 0 0, .delete 0 0, .delete 1 0, .delete 1 0,
   .delete 1 1, .delete 1 1, .delete 1 1, .delete 1 2, .delete 1 1, .delete 1 0, .delete 1 0,
   .delete 1 5, .insert 1 0 (2096145000, -180437000, 2379855000), .delete 1 1, .delete 1 0,
   .delete 1 0, .delete 1 2, .delete 1 7, .delete 1 0, .delete 1 1, .delete 1 0, .delete 1 0,
   .delete 1 0, .delete 1 0, .insert 1 0 (344335000, 846799000, 748773000), .delete 1 1,
   .delete 1 0, .delete 1 0, .delete 1 2, .delete 1 0, .delete 1 0, .delete 1 0, .delete 0 11,
   .insert 0 0 (1935914000, -86410000, 2230452000), .delete 0 1, .delete 0 13, .delete 0 0,
   .delete 0 0, .delete 0 0, .delete 0 0, .delete 0 4, .delete 1 1, .delete 1 0, .delete 1 0,
   .delete 1 0, .delete 1 6, .delete 1 2, .delete 1 2, .delete 1 0, .delete 1 0, .delete 1 1,
   .delete 0 5, .delete 0 4, .delete 0 5, .delete 0 0,
   .insert 0 1 (1743791000, -63206000, 2325747000), .delete 0 1, .delete 0 0, .delete 0 0,
   .delete 0 5, .delete 0 2, .delete 1 4, .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0,
   .delete 1 0, .delete 1 0, .delete 1 5, .delete 1 2, .delete 0 4, .delete 0 0, .delete 0 13,
   .delete 1 4, .delete 0 5, .delete 0 12, .delete 1 5, .delete 1 4, .delete 1 3, .delete 0 9,
   .delete 0 0, .delete 0 3, .insert 0 3 (1963912000, -108836000, 2282831000), .delete 0 1,
   .insert 0 0 (2261024000, -350937000, 2260189000), .delete 0 1, .delete 0 0,
   .insert 1 1 (796940000, 189245000, 1878635000), .delete 1 1, .delete 0 10, .delete 0 2,
   .insert 0 0 (1857716000, -123810000, 2237415000), .delete 0 1, .delete 0 9,
   .insert 0 9 (1954420000, -96132000, 2246826000), .delete 0 1,
   .insert 1 2 (1428460000, 38019000, 1929741000), .delete 1 1,
   .insert 0 8 (1907027000, -109617000, 2239495000), .delete 0 1, .delete 0 8, .delete 0 3,
   .delete 0 3, .delete 0 6, .insert 0 4 (1771935105, -75005825, 2306729192),
   .insert 0 1 (1766597577, -71969093, 2311042116),
   .insert 0 1 (1759899856, -68158491, 2316454126),
   .insert 0 1 (1757282714, -66669495, 2318568876),
   .insert 0 2 (1935764046, -86391950, 2230526985),
   .insert 0 1 (1935764122, -86391960, 2230526948),
   .insert 0 2 (1935763991, -86391883, 2230526406),
   .insert 0 1 (1935763915, -86391873, 2230526444),
   .insert 0 2 (1757143144, -67002260, 2318691883),
   .insert 0 1 (1760039426, -67825726, 2317161521),
   .insert 0 2 (1953041969, -96524099, 2246612839),
   .insert 0 1 (1953043445, -96523679, 2246613067),
   .insert 0 2 (1953046093, -96525231, 2246692295),
   .insert 0 1 (1953044617, -96525653, 2246692151),
   .insert 0 1 (1896194251, -112797001, 2241159611),
   .insert 0 1 (1888958269, -114868037, 2240455422),
   .insert 1 1 (1953046017, -96525830, 2246617848),
   .insert 1 1 (1953044693, -96525054, 2246616616),
   .insert 1 1 (1953043369, -96524277, 2246615382),
   .insert 1 1 (1953042045, -96523501, 2246614150),
   .insert 1 1 (1935764117, -86391974, 2230526950),
   .insert 1 1 (1935764051, -86391936, 2230526889),
   .insert 1 1 (1935763986, -86391897, 2230526827),
   .insert 1 1 (1935763920, -86391859, 2230526766),
   .insert 1 3 (1766348106, -72532659, 2157525310),
   .insert 1 1 (1772184576, -74442259, 2161459915),
   .insert 1 1 (1888999571, -112662283, 2240209722),
   .insert 1 1 (1896152949, -115002755, 2245032109)]

/-- The drawing at the end of the moves from `tripleMAtDTurned`. -/
def pairMJoinLeftEnd : List (List Point) :=
  [
    [(1896194251, -112797001, 2241159611), (1888958269, -114868037, 2240455422),
     (1857716000, -123810000, 2237415000), (1771935105, -75005825, 2306729192),
     (1766597577, -71969093, 2311042116), (1759899856, -68158491, 2316454126),
     (1757282714, -66669495, 2318568876), (1753357000, -64436000, 2321741000),
     (1935764046, -86391950, 2230526985), (1935764122, -86391960, 2230526948),
     (1935914000, -86410000, 2230452000), (1935763991, -86391883, 2230526406),
     (1935763915, -86391873, 2230526444), (1743791000, -63206000, 2325747000),
     (1757143144, -67002260, 2318691883), (1760039426, -67825726, 2317161521),
     (1907027000, -109617000, 2239495000), (1953041969, -96524099, 2246612839),
     (1953043445, -96523679, 2246613067), (1954420000, -96132000, 2246826000),
     (1953046093, -96525231, 2246692295), (1953044617, -96525653, 2246692151)],
    [(1888999571, -112662283, 2240209722), (1896152949, -115002755, 2245032109),
     (2096145000, -180437000, 2379855000), (1953046017, -96525830, 2246617848),
     (1953044693, -96525054, 2246616616), (1953043369, -96524277, 2246615382),
     (1953042045, -96523501, 2246614150), (1935764117, -86391974, 2230526950),
     (1935764051, -86391936, 2230526889), (1935763986, -86391897, 2230526827),
     (1935763920, -86391859, 2230526766), (344335000, 846799000, 748773000),
     (1428460000, 38019000, 1929741000), (1766348106, -72532659, 2157525310),
     (1772184576, -74442259, 2161459915)]]

set_option maxRecDepth 100000 in
/-- The moves from `tripleMAtDTurned` are checked. -/
theorem pairMJoinLeft_run :
    run pairMJoinLeftSteps (scaleState 1000 tripleMAtDTurned) = some pairMJoinLeftEnd :=
  FurtherNotions.WidePolygons.eq_some_of_runsB 100000000000 (by decide +kernel)

/-- The checked moves from `pairMAtK` to a drawing of the code. -/
def pairMJoinRightSteps : List Step :=
  [.delete 1 1, .delete 1 1, .insert 1 0 (820000000, -1319932000, 548472000), .delete 1 1,
   .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0,
   .delete 1 0, .delete 1 2, .delete 1 0, .delete 1 1, .delete 1 1, .delete 1 0, .delete 1 0,
   .insert 1 1 (594919000, 19601000, -72145000), .delete 1 1, .delete 1 0, .delete 1 0,
   .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0,
   .insert 1 0 (524905000, 11080000, 1637524000), .delete 1 1,
   .insert 1 0 (83306000, -1831259000, 2611295000), .delete 1 1, .delete 1 0, .delete 1 0,
   .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0,
   .insert 1 1 (632904000, 200827000, -197769000), .delete 1 1, .delete 1 0,
   .insert 1 5 (545832000, 2400000, -124755000), .delete 0 1,
   .insert 0 0 (466641000, -22887000, -128427000), .delete 1 12,
   .insert 1 2 (562713000, 1316000, -100317000), .delete 1 1, .delete 1 0, .delete 1 0,
   .insert 1 0 (578135000, 13387000, -84584000), .insert 1 4 (613763000, 27309000, -58078000),
   .insert 1 3 (501003000, -33516000, -106796000), .insert 0 2 (751033000, 79115000, 43938000),
   .delete 0 1, .insert 0 0 (447603000, -33538000, -84027000), .delete 0 1, .delete 1 3,
   .delete 1 2, .delete 1 9, .insert 1 0 (456755000, -30087000, -80157000), .delete 1 1,
   .insert 0 1 (466043000, -29395000, -167959000), .delete 0 1,
   .insert 1 0 (507524000, -28350000, -62048000), .delete 1 1, .delete 1 0, .delete 1 3,
   .delete 1 3, .delete 1 5, .delete 1 2, .insert 1 0 (558642000, -36934000, -66759000),
   .delete 1 1, .insert 0 1 (466958823, -26351856, -75864103),
   .insert 0 1 (465641487, -26840938, -76419661), .insert 0 1 (456921907, -30078215, -80096954),
   .insert 0 1 (456903659, -30084989, -80104649), .insert 0 1 (456885412, -30091764, -80112345),
   .insert 0 1 (456867164, -30098538, -80120040), .insert 0 3 (466364444, -25896746, -146709312),
   .insert 0 1 (466235866, -27296048, -155209187), .insert 0 2 (577802898, 13157604, -84862796),
   .insert 0 1 (577954874, 13215468, -84749799), .insert 0 1 (586181403, 16347721, -78633174),
   .insert 0 1 (589666775, 17674777, -76041715), .insert 0 1 (596862757, 20414648, -70691328),
   .insert 0 1 (598175427, 20914448, -69715325), .insert 0 1 (612967226, 26546429, -58717263),
   .insert 0 1 (613387482, 26706441, -58404792), .insert 1 3 (577814857, 13136420, -84910599),
   .insert 1 1 (577942915, 13236652, -84779959), .insert 1 2 (586175361, 16363811, -78625107),
   .insert 1 1 (589672817, 17658687, -76033064), .insert 1 2 (596869069, 20398661, -70689278),
   .insert 1 1 (598169115, 20930435, -69718797), .insert 1 2 (613323766, 26797076, -58147175),
   .insert 1 1 (613030942, 26455794, -58193292), .insert 1 2 (456885998, -30095804, -80139774),
   .insert 1 1 (456866578, -30094498, -80142328), .insert 1 2 (456903056, -30081935, -80104189),
   .insert 1 1 (456922510, -30081269, -80097250)]

/-- The drawing at the end of the moves from `pairMAtK`. -/
def pairMJoinRightEnd : List (List Point) :=
  [
    [(612967226, 26546429, -58717263), (613387482, 26706441, -58404792),
     (751033000, 79115000, 43938000), (466958823, -26351856, -75864103),
     (465641487, -26840938, -76419661), (456921907, -30078215, -80096954),
     (456903659, -30084989, -80104649), (456885412, -30091764, -80112345),
     (456867164, -30098538, -80120040), (447603000, -33538000, -84027000),
     (466641000, -22887000, -128427000), (466364444, -25896746, -146709312),
     (466235866, -27296048, -155209187), (466043000, -29395000, -167959000),
     (577802898, 13157604, -84862796), (577954874, 13215468, -84749799),
     (586181403, 16347721, -78633174), (589666775, 17674777, -76041715),
     (596862757, 20414648, -70691328), (598175427, 20914448, -69715325)],
    [(456903056, -30081935, -80104189), (456922510, -30081269, -80097250),
     (507524000, -28350000, -62048000), (562713000, 1316000, -100317000),
     (577814857, 13136420, -84910599), (577942915, 13236652, -84779959),
     (578135000, 13387000, -84584000), (586175361, 16363811, -78625107),
     (589672817, 17658687, -76033064), (594919000, 19601000, -72145000),
     (596869069, 20398661, -70689278), (598169115, 20930435, -69718797),
     (613763000, 27309000, -58078000), (613323766, 26797076, -58147175),
     (613030942, 26455794, -58193292), (558642000, -36934000, -66759000),
     (456885998, -30095804, -80139774), (456866578, -30094498, -80142328),
     (456755000, -30087000, -80157000)]]

set_option maxRecDepth 100000 in
/-- The moves from `pairMAtK` are checked. -/
theorem pairMJoinRight_run :
    run pairMJoinRightSteps (scaleState 1000 pairMAtK) = some pairMJoinRightEnd :=
  FurtherNotions.WidePolygons.eq_some_of_runsB 100000000000 (by decide +kernel)

end Kirby.ExoticTrace.Chain
