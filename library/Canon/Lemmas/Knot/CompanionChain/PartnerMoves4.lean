/-
Checked moves of the run of the drawing of the partner, file 4.
-/
import Canon.Lemmas.Knot.CompanionChain.PartnerStates1

/-!
# Checked moves of the run of the drawing of the partner, file 4

## Main results

* `Knot.CompanionChain.partner_run7` to `Knot.CompanionChain.partner_run8`:
  checked steps join the states.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 7 of the run of the drawing of the partner. -/
def partnerSteps7 : List Step :=
  [.insert 0 8 (vertex 36000 45000 (-2000)), .delete 0 27, .delete 0 1,
   .insert 0 0 (vertex 39000 44000 0), .insert 0 2 (vertex 39000 43000 (-2000)), .delete 0 27,
   .insert 0 1 (vertex 40000 42000 (-2000)), .delete 0 27, .delete 0 9, .delete 0 18,
   .insert 0 22 (vertex 41000 40000 0), .delete 0 25, .insert 0 17 (vertex 37000 40000 (-1000)),
   .delete 0 25, .insert 0 16 (vertex 36000 43000 0), .insert 0 1 (vertex 38000 42000 (-1000)),
   .delete 0 1, .insert 0 9 (vertex 37000 42000 1000), .insert 0 10 (vertex 35000 45000 (-2000)),
   .delete 0 1, .insert 0 2 (vertex 40000 41000 1000), .delete 0 1, .delete 0 14,
   .insert 0 1 (vertex 43000 43000 (-4000)), .delete 0 26, .insert 0 12 (vertex 41000 41000 3000),
   .delete 0 26, .delete 0 3, .insert 0 0 (vertex 36000 43000 0), .delete 0 25,
   .insert 0 2 (vertex 40000 36000 2000), .delete 0 1, .insert 0 0 (vertex 40000 40000 (-1000)),
   .delete 0 1, .insert 0 14 (vertex 40000 43000 0), .delete 0 25,
   .insert 0 18 (vertex 42000 42000 0), .delete 0 25, .insert 0 10 (vertex 42000 40000 (-2000)),
   .delete 0 25, .insert 0 18 (vertex 29000 32000 (-5000)),
   .insert 0 0 (vertex 38000 41000 (-1000)), .delete 0 26, .insert 0 2 (vertex 37000 38000 (-2000)),
   .delete 0 26, .insert 0 18 (vertex 39000 39000 0), .delete 0 26, .delete 0 8,
   .insert 0 14 (vertex 40000 41000 1000), .delete 0 25, .insert 0 23 (vertex 36000 44000 (-2000)),
   .delete 0 25, .insert 0 24 (vertex 41000 39000 (-2000)), .delete 0 25,
   .insert 0 8 (vertex 36000 43000 (-1000)), .insert 0 0 (vertex 38000 43000 0), .delete 0 26,
   .delete 0 2, .insert 0 9 (vertex 35000 42000 1000), .insert 0 2 (vertex 38000 42000 0),
   .delete 0 26, .insert 0 2 (vertex 42000 43000 (-2000)), .delete 0 26,
   .insert 0 10 (vertex 37000 47000 3000), .delete 0 26, .insert 0 6 (vertex 37000 43000 (-1000)),
   .delete 0 26, .delete 0 11, .insert 0 10 (vertex 38000 46000 2000), .delete 0 25,
   .insert 0 21 (vertex 40000 54000 (-3000)), .delete 0 25, .insert 0 8 (vertex 40000 41000 2000),
   .delete 0 25, .insert 0 2 (vertex 39000 43000 0), .delete 0 1,
   .insert 0 0 (vertex 38000 43000 0), .delete 0 25, .insert 0 11 (vertex 36000 42000 1000),
   .delete 0 1, .insert 0 1 (vertex 43000 41000 0), .delete 0 1,
   .insert 0 1 (vertex 36000 39000 (-1000)), .delete 0 25, .insert 0 3 (vertex 40000 45000 1000),
   .insert 0 5 (vertex 35000 45000 (-2000)), .insert 0 0 (vertex 40000 39000 0), .delete 0 27,
   .delete 0 26, .delete 0 24, .insert 0 6 (vertex 40000 41000 3000), .delete 0 25,
   .insert 0 13 (vertex 35000 40000 (-2000)), .delete 0 25, .insert 0 6 (vertex 38000 35000 1000),
   .delete 0 25, .insert 0 14 (vertex 40000 37000 (-2000)), .delete 0 25,
   .insert 0 15 (vertex 40000 43000 0), .delete 0 25, .insert 0 8 (vertex 39000 43000 0),
   .delete 0 1, .insert 0 1 (vertex 38000 39000 0), .delete 0 1,
   .insert 0 7 (vertex 38000 40000 (-1000)), .insert 0 9 (vertex 42000 39000 (-2000)), .delete 0 1,
   .insert 0 20 (vertex 46000 42000 0), .delete 0 1, .insert 0 3 (vertex 41000 46000 (-1000)),
   .insert 0 2 (vertex 41000 40000 (-2000)), .delete 0 1, .insert 0 0 (vertex 41000 39000 0),
   .delete 0 1, .insert 0 8 (vertex 40000 39000 0), .delete 0 27,
   .insert 0 5 (vertex 39000 39000 0), .delete 0 27, .insert 0 10 (vertex 39000 40000 (-1000)),
   .delete 0 27, .insert 0 18 (vertex 38000 48000 (-2000)), .delete 0 27, .delete 0 6,
   .insert 0 5 (vertex 38000 39000 0), .delete 0 26, .insert 0 6 (vertex 35000 44000 (-2000)),
   .delete 0 1, .insert 0 6 (vertex 38000 42000 (-1000)), .delete 0 26,
   .insert 0 21 (vertex 39000 45000 0), .delete 0 1, .insert 0 15 (vertex 35000 41000 1000),
   .delete 0 26, .insert 0 23 (vertex 45000 41000 (-1000)), .delete 0 26,
   .insert 0 10 (vertex 39000 44000 (-1000)), .delete 0 26, .insert 0 23 (vertex 43000 41000 0),
   .delete 0 1, .insert 0 0 (vertex 40000 40000 (-1000)), .delete 0 1,
   .insert 0 21 (vertex 39000 40000 (-1000)), .insert 0 12 (vertex 42000 39000 0), .delete 0 27,
   .delete 0 17, .insert 0 0 (vertex 38915 40022 (-957)), .insert 0 1 (vertex 38857 40036 (-929)),
   .insert 0 1 (vertex 38400 40150 (-700)), .insert 0 1 (vertex 38076 40230 (-538)),
   .insert 0 2 (vertex 37980 41851 (-277)), .insert 0 1 (vertex 38020 41863 (-295)),
   .insert 0 1 (vertex 38060 41874 (-311)), .insert 0 1 (vertex 38100 41886 (-329)),
   .insert 0 1 (vertex 38592 42026 (-539)), .insert 0 1 (vertex 38620 42034 (-551)),
   .insert 0 1 (vertex 38648 42042 (-563)), .insert 0 1 (vertex 38676 42050 (-575)),
   .insert 0 1 (vertex 39815 42375 (-1063)), .insert 0 1 (vertex 39925 42407 (-1111)),
   .insert 0 1 (vertex 40070 42449 (-1173)), .insert 0 1 (vertex 40112 42461 (-1191)),
   .insert 0 1 (vertex 40153 42472 (-1208)), .insert 0 1 (vertex 40195 42484 (-1226)),
   .insert 0 1 (vertex 40508 42573 (-1361)), .insert 0 1 (vertex 40576 42593 (-1389)),
   .insert 0 1 (vertex 40642 42612 (-1418)), .insert 0 1 (vertex 40710 42632 (-1446)),
   .insert 0 1 (vertex 40881 42680 (-1521)), .insert 0 1 (vertex 41019 42720 (-1579)),
   .insert 0 2 (vertex 42423 42154 (-1154)), .insert 0 1 (vertex 42653 41692 (-692)),
   .insert 0 2 (vertex 40993 40331 (-669)), .insert 0 1 (vertex 40807 40269 (-731)),
   .insert 0 1 (vertex 40559 40186 (-814)), .insert 0 1 (vertex 40499 40166 (-834)),
   .insert 0 1 (vertex 40439 40146 (-854)), .insert 0 1 (vertex 40379 40126 (-874)),
   .insert 0 2 (vertex 39625 39812 (-812)), .insert 0 1 (vertex 39375 39688 (-688)),
   .insert 0 1 (vertex 39085 39543 (-543)), .insert 0 1 (vertex 38809 39405 (-405)),
   .insert 0 2 (vertex 38182 39911 (-182)), .insert 0 1 (vertex 38294 40469 (-294)),
   .insert 0 1 (vertex 38452 41260 (-452)), .insert 0 1 (vertex 38472 41356 (-472)),
   .insert 0 1 (vertex 38490 41452 (-490)), .insert 0 1 (vertex 38510 41548 (-510)),
   .insert 0 1 (vertex 38597 41984 (-597)), .insert 0 1 (vertex 38615 42076 (-615)),
   .insert 0 1 (vertex 38634 42168 (-634)), .insert 0 1 (vertex 38652 42260 (-652)),
   .insert 0 1 (vertex 38725 42623 (-725)), .insert 0 1 (vertex 38775 42877 (-775)),
   .insert 0 1 (vertex 38850 43248 (-850)), .insert 0 1 (vertex 38854 43270 (-854)),
   .insert 0 1 (vertex 38858 43291 (-858)), .insert 0 1 (vertex 38862 43313 (-862)),
   .insert 0 2 (vertex 39188 44188 (-1000)), .insert 0 1 (vertex 39312 44312 (-1000)),
   .insert 0 1 (vertex 39719 44719 (-1000)), .insert 0 1 (vertex 40031 45031 (-1000)),
   .insert 0 2 (vertex 40446 44339 (-446)), .insert 0 1 (vertex 40268 43803 (-268)),
   .insert 0 2 (vertex 40041 42879 (-80)), .insert 0 1 (vertex 40055 42835 (-110)),
   .insert 0 1 (vertex 40070 42791 (-139)), .insert 0 1 (vertex 40084 42747 (-169)),
   .insert 0 1 (vertex 40167 42498 (-335)), .insert 0 1 (vertex 40181 42458 (-361)),
   .insert 0 1 (vertex 40193 42420 (-387)), .insert 0 1 (vertex 40207 42380 (-413)),
   .insert 0 1 (vertex 40466 41602 (-932)), .insert 0 1 (vertex 40534 41398 (-1068)),
   .insert 0 1 (vertex 40628 41114 (-1258)), .insert 0 1 (vertex 40644 41068 (-1288)),
   .insert 0 1 (vertex 40659 41023 (-1318)), .insert 0 1 (vertex 40675 40977 (-1348)),
   .insert 0 1 (vertex 40875 40375 (-1750)), .insert 0 1 (vertex 40925 40225 (-1850)),
   .insert 0 2 (vertex 41188 39812 (-1625)), .insert 0 1 (vertex 41312 39688 (-1375)),
   .insert 0 2 (vertex 41179 39586 (-235)), .insert 0 1 (vertex 40911 39778 (-311)),
   .insert 0 1 (vertex 40536 40046 (-419)), .insert 0 1 (vertex 40486 40082 (-433)),
   .insert 0 1 (vertex 40434 40118 (-448)), .insert 0 1 (vertex 40384 40154 (-462)),
   .insert 0 1 (vertex 39973 40448 (-579)), .insert 0 1 (vertex 39683 40656 (-663)),
   .insert 0 1 (vertex 38801 41285 (-914)), .insert 0 1 (vertex 38681 41371 (-948)),
   .insert 0 1 (vertex 38560 41457 (-983)), .insert 0 1 (vertex 38440 41543 (-1017)),
   .insert 0 1 (vertex 38227 41695 (-1078)), .insert 0 1 (vertex 38137 41759 (-1104)),
   .insert 0 1 (vertex 38045 41825 (-1130)), .insert 0 1 (vertex 37955 41889 (-1156)),
   .insert 0 2 (vertex 38189 44797 (-405)), .insert 0 1 (vertex 38513 44879 (-243)),
   .insert 0 2 (vertex 39188 44438 (-375)), .insert 0 1 (vertex 39312 44062 (-625)),
   .insert 0 1 (vertex 39661 43019 (-1320)), .insert 0 1 (vertex 39673 42981 (-1346)),
   .insert 0 1 (vertex 39686 42942 (-1372)), .insert 0 1 (vertex 39698 42904 (-1398)),
   .insert 0 1 (vertex 39783 42652 (-1565)), .insert 0 1 (vertex 39817 42548 (-1635)),
   .insert 0 1 (vertex 39853 42443 (-1704)), .insert 0 1 (vertex 39887 42339 (-1774)),
   .insert 0 3 (vertex 40425 41425 1300), .insert 0 1 (vertex 40575 41575 700),
   .insert 0 1 (vertex 40750 41750 0), .insert 0 1 (vertex 40850 41850 (-400)),
   .insert 0 2 (vertex 40884 42058 (-942)), .insert 0 1 (vertex 40808 42096 (-904)),
   .insert 0 1 (vertex 40227 42386 (-614)), .insert 0 1 (vertex 40173 42414 (-586)),
   .insert 0 1 (vertex 40118 42441 (-559)), .insert 0 1 (vertex 40064 42469 (-531)),
   .insert 0 1 (vertex 39873 42564 (-436)), .insert 0 1 (vertex 39727 42636 (-364)),
   .insert 0 2 (vertex 38788 42788 (-212)), .insert 0 1 (vertex 38712 42712 (-288)),
   .insert 0 1 (vertex 38638 42638 (-362)), .insert 0 1 (vertex 38562 42562 (-438)),
   .insert 0 2 (vertex 38060 41910 (-970)), .insert 0 1 (vertex 38100 41850 (-950)),
   .insert 0 1 (vertex 38157 41765 (-922)), .insert 0 1 (vertex 38207 41689 (-896)),
   .insert 0 1 (vertex 38392 41413 (-804)), .insert 0 1 (vertex 38532 41203 (-734)),
   .insert 0 1 (vertex 38715 40927 (-642)), .insert 0 1 (vertex 38885 40673 (-558)),
   .insert 0 1 (vertex 39164 40255 (-419)), .insert 0 1 (vertex 39298 40053 (-351)),
   .insert 0 1 (vertex 39433 39851 (-284)), .insert 0 1 (vertex 39567 39649 (-216)),
   .insert 0 1 (vertex 39773 39341 (-114)), .insert 0 1 (vertex 39863 39205 (-68)),
   .insert 0 3 (vertex 40387 39323 (-1225)), .insert 0 1 (vertex 40437 39619 (-1127)),
   .insert 0 1 (vertex 40506 40036 (-988)), .insert 0 1 (vertex 40516 40092 (-970)),
   .insert 0 1 (vertex 40524 40148 (-950)), .insert 0 1 (vertex 40534 40204 (-932)),
   .insert 0 1 (vertex 40662 40969 (-677)), .insert 0 1 (vertex 40672 41031 (-657)),
   .insert 0 1 (vertex 40683 41094 (-635)), .insert 0 1 (vertex 40693 41156 (-615)),
   .insert 0 1 (vertex 40788 41731 (-423))]

/-- The moves of part 7 are checked. -/
theorem partner_run7 :
    run partnerSteps7 partner6 =
      some partner7 :=
  eq_some_of_shifted (by decide +kernel)

/-- The moves of part 8 of the run of the drawing of the partner. -/
def partnerSteps8 : List Step :=
  [.insert 0 1 (vertex 40812 41869 (-377)), .insert 0 1 (vertex 40834 42008 (-331)),
   .insert 0 1 (vertex 40858 42146 (-285)), .insert 0 1 (vertex 40902 42415 (-196)),
   .insert 0 1 (vertex 40910 42461 (-180)), .insert 0 1 (vertex 40918 42506 (-165)),
   .insert 0 1 (vertex 40926 42552 (-149)), .insert 0 1 (vertex 40943 42657 (-114)),
   .insert 0 1 (vertex 40957 42743 (-86)), .insert 0 2 (vertex 40478 43870 (-349)),
   .insert 0 1 (vertex 40236 44272 (-509)), .insert 0 1 (vertex 39996 44674 (-670)),
   .insert 0 1 (vertex 39754 45076 (-830)), .insert 0 2 (vertex 38312 45189 (-1375)),
   .insert 0 1 (vertex 38390 44487 (-1219)), .insert 0 1 (vertex 38506 43445 (-988)),
   .insert 0 1 (vertex 38508 43425 (-984)), .insert 0 1 (vertex 38511 43405 (-979)),
   .insert 0 1 (vertex 38513 43385 (-975)), .insert 0 1 (vertex 38589 42696 (-821)),
   .insert 0 1 (vertex 38611 42504 (-779)), .insert 0 1 (vertex 38638 42256 (-723)),
   .insert 0 1 (vertex 38648 42172 (-705)), .insert 0 1 (vertex 38657 42088 (-686)),
   .insert 0 1 (vertex 38667 42004 (-668)), .insert 0 1 (vertex 38726 41460 (-546)),
   .insert 0 1 (vertex 38756 41196 (-488)), .insert 0 1 (vertex 38785 40932 (-429)),
   .insert 0 1 (vertex 38815 40668 (-371)), .insert 0 1 (vertex 38871 40168 (-260)),
   .insert 0 1 (vertex 38901 39890 (-198)), .insert 0 1 (vertex 38934 39592 (-131)),
   .insert 0 1 (vertex 38960 39356 (-79)), .insert 0 2 (vertex 39670 39224 (-111)),
   .insert 0 1 (vertex 39966 39322 (-161)), .insert 0 1 (vertex 40264 39422 (-210)),
   .insert 0 1 (vertex 40560 39520 (-260)), .insert 0 1 (vertex 40994 39665 (-332)),
   .insert 0 1 (vertex 41096 39699 (-350)), .insert 0 1 (vertex 41199 39733 (-366)),
   .insert 0 1 (vertex 41301 39767 (-384)), .insert 0 2 (vertex 42942 41771 (-1000)),
   .insert 0 1 (vertex 42134 42075 (-1000)), .insert 0 1 (vertex 40983 42506 (-1000)),
   .insert 0 1 (vertex 40861 42552 (-1000)), .insert 0 1 (vertex 40737 42599 (-1000)),
   .insert 0 1 (vertex 40615 42645 (-1000)), .insert 0 1 (vertex 40143 42821 (-1000)),
   .insert 0 1 (vertex 39953 42893 (-1000)), .insert 0 1 (vertex 39762 42964 (-1000)),
   .insert 0 1 (vertex 39572 43036 (-1000)), .insert 0 1 (vertex 38948 43269 (-1000)),
   .insert 0 1 (vertex 38772 43335 (-1000)), .insert 0 1 (vertex 38595 43402 (-1000)),
   .insert 0 1 (vertex 38419 43468 (-1000)), .insert 0 2 (vertex 38427 43429 (-715)),
   .insert 0 1 (vertex 38597 43361 (-681)), .insert 0 1 (vertex 38767 43293 (-647)),
   .insert 0 1 (vertex 38937 43225 (-613)), .insert 0 1 (vertex 39596 42961 (-481)),
   .insert 0 1 (vertex 39788 42885 (-443)), .insert 0 1 (vertex 39981 42807 (-404)),
   .insert 0 1 (vertex 40173 42731 (-366)), .insert 0 1 (vertex 40451 42619 (-310)),
   .insert 0 1 (vertex 40633 42547 (-274)), .insert 0 1 (vertex 40815 42474 (-237)),
   .insert 0 1 (vertex 40997 42402 (-201)), .insert 0 2 (vertex 40701 41134 (-434)),
   .insert 0 1 (vertex 40675 41116 (-442)), .insert 0 1 (vertex 40649 41100 (-451)),
   .insert 0 1 (vertex 40623 41082 (-459)), .insert 0 1 (vertex 39977 40651 (-674)),
   .insert 0 1 (vertex 39679 40453 (-774)), .insert 0 1 (vertex 39289 40192 (-904)),
   .insert 0 1 (vertex 39173 40116 (-942))]

/-- The moves of part 8 are checked. -/
theorem partner_run8 :
    run partnerSteps8 partner7 =
      some partner8 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
